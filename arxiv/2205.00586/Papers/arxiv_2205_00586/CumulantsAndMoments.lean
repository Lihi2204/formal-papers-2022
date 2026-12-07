module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v2), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00586.CharacteristicFunction
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.ComplexMGF

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Poisson.Transforms
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Generalized Tempered Stable Cumulants, Central Moments, and Exponential Moments

Formalization under standard Lean axioms of the closed-form cumulants $\kappa_k$, skewness,
kurtosis, exponential moment-generating function on $(-\lambda_-, \lambda_+)$, analytic
characteristic exponent, canonical `ProbabilityTheory.cumulant` evaluation, and central-moment
identities from Sections 2.1 and 4 of A. H. Nzokem and V. T. Montshiwa, *Fitting Generalized
Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach* (`arXiv:2205.00586v2`).

## Main declarations

- **Cumulants, skewness, and kurtosis** (Section 2.1, Eq. 2.17; Section 4, Table 3):
  `gtsCumulant`, `GTSParams.cumulant`, `gtsCumulant_succ_eq_integral_pow`,
  `gtsCumulant_even_pos`, `gtsCumulant_two_pos`, `gtsCumulant_time_scale`,
  `gtsCumulant_spatial_scale`, `gtsSkewness`, `gtsKurtosis`, `gtsExcessKurtosis`,
  `three_lt_gtsKurtosis`.
- **Exponential moments and cumulants** (Section 2.1, Theorem 2.3):
  `mem_integrableExpSet_oneSidedGTSLaw`, `mgf_id_oneSidedGTSLaw`,
  `mem_integrableExpSet_gtsTimeMeasure`, `mgf_id_gtsTimeMeasure`, `cgf_id_gtsTimeMeasure`,
  `mem_integrableExpSet_gtsMeasure`, `zero_mem_interior_integrableExpSet_gtsMeasure`,
  `gtsComplexExp`, `differentiableOn_gtsComplexExp`, `iteratedDeriv_gtsComplexExp_zero`,
  `iteratedDeriv_cgf_gtsMeasure_zero`, `cumulant_id_gtsMeasure`, `cumulant_of_hasLaw_gtsMeasure`,
  `cumulant_id_gtsTimeMeasure`, `GTSParams.probCumulant_eq_cumulant`,
  `integral_id_gtsMeasure`, `variance_id_gtsMeasure`,
  `centralMoment_three_id_gtsMeasure`, `centralMoment_four_id_gtsMeasure`,
  `centralMoment_three_div_variance_rpow_eq_gtsSkewness`,
  `centralMoment_four_div_variance_sq_eq_gtsKurtosis`.

## Source correspondence

- `arXiv:2205.00586v2`, Section 2.1, Theorem 2.3, Eq. 2.17:
  `gtsCumulant`, `cumulant_id_gtsMeasure`, `cumulant_of_hasLaw_gtsMeasure`,
  `cumulant_id_gtsTimeMeasure`, `iteratedDeriv_cgf_gtsMeasure_zero`, `integral_id_gtsMeasure`,
  `variance_id_gtsMeasure`, `centralMoment_three_id_gtsMeasure`, `centralMoment_four_id_gtsMeasure`.
- `arXiv:2205.00586v2`, Section 4, Table 3: `gtsSkewness`, `gtsKurtosis`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2205_00586

section CumulantDefinitions
/-- Closed-form $k$-th cumulant $\kappa_k$ of $\mathrm{GTS}(\mu, \beta_+, \beta_-, \alpha_+,
\alpha_-, \lambda_+, \lambda_-)$. -/
def gtsCumulant (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => μ + αPos * Real.Gamma (1 - βPos) / lamPos ^ (1 - βPos) -
      αNeg * Real.Gamma (1 - βNeg) / lamNeg ^ (1 - βNeg)
  | k + 2 =>
      αPos * Real.Gamma (((k + 2 : ℕ) : ℝ) - βPos) / lamPos ^ (((k + 2 : ℕ) : ℝ) - βPos) +
        (-1 : ℝ) ^ (k + 2) *
          (αNeg * Real.Gamma (((k + 2 : ℕ) : ℝ) - βNeg) / lamNeg ^ (((k + 2 : ℕ) : ℝ) - βNeg))

@[simp, grind =] theorem gtsCumulant_zero (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 0 = 0 := by rfl

/-- Closed-form first cumulant $\kappa_1$ of the GTS distribution. -/
theorem gtsCumulant_one (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1 =
      μ + αPos * Real.Gamma (1 - βPos) / lamPos ^ (1 - βPos) -
        αNeg * Real.Gamma (1 - βNeg) / lamNeg ^ (1 - βNeg) := by rfl

/-- Closed-form $k$-th cumulant $\kappa_k$ for $k \ge 2$. -/
theorem gtsCumulant_of_two_le (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k =
      αPos * Real.Gamma ((k : ℝ) - βPos) / lamPos ^ ((k : ℝ) - βPos) +
        (-1 : ℝ) ^ k * (αNeg * Real.Gamma ((k : ℝ) - βNeg) / lamNeg ^ ((k : ℝ) - βNeg)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm 2 m]; rfl

/-- Unified formula for $\kappa_{k+1}$ across all $k \in \mathbb{N}$. -/
theorem gtsCumulant_succ (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (k : ℕ) :
    gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg (k + 1) =
      (if k = 0 then μ else 0) +
        αPos * Real.Gamma (((k + 1 : ℕ) : ℝ) - βPos) / lamPos ^ (((k + 1 : ℕ) : ℝ) - βPos) +
        (-1 : ℝ) ^ (k + 1) *
          (αNeg * Real.Gamma (((k + 1 : ℕ) : ℝ) - βNeg) /
            lamNeg ^ (((k + 1 : ℕ) : ℝ) - βNeg)) := by
  cases k with
  | zero => simp [gtsCumulant_one]; ring
  | succ m => rw [gtsCumulant_of_two_le _ _ _ _ _ _ _ (by omega)]; simp

/-- Integral representation of $\kappa_{k+1}$ against `gtsLevyMeasure`. -/
theorem gtsCumulant_succ_eq_integral_pow {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (k : ℕ) :
    gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg (k + 1) =
      (if k = 0 then μ else 0) +
        ∫ x : ℝ, x ^ (k + 1) ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsCumulant_succ,
    integral_pow_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg (Nat.succ_pos k),
    pow_succ (-1 : ℝ) k, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]; ring

/-- Integral representation $\kappa_1 = \mu + \int x\,V(dx)$ against `gtsLevyMeasure`. -/
theorem gtsCumulant_one_eq_integral {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1 =
      μ + ∫ x : ℝ, x ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  simpa using gtsCumulant_succ_eq_integral_pow (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg 0

/-- Integral representation $\kappa_k = \int x^k\,V(dx)$ for $k \ge 2$. -/
theorem gtsCumulant_of_two_le_eq_integral_pow {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) {k : ℕ} (hk : 2 ≤ k) :
    gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k =
      ∫ x : ℝ, x ^ k ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm 2 m]
  simpa using
    gtsCumulant_succ_eq_integral_pow (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg (m + 1)

/-- Nonnegativity of even-order GTS cumulants. -/
theorem gtsCumulant_even_nonneg {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) {k : ℕ} (hk : Even k) :
    0 ≤ gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  rw [gtsCumulant_of_two_le _ _ _ _ _ _ _ hk2, hk.neg_one_pow, one_mul]
  exact add_nonneg (div_nonneg (mul_nonneg hαPos (Real.Gamma_pos_of_pos (by linarith)).le)
    (Real.rpow_pos_of_pos hlamPos _).le) (div_nonneg (mul_nonneg hαNeg
    (Real.Gamma_pos_of_pos (by linarith)).le) (Real.rpow_pos_of_pos hlamNeg _).le)

/-- Strict positivity of nonzero even-order GTS cumulants when $\alpha_+ > 0 \lor \alpha_- > 0$. -/
theorem gtsCumulant_even_pos {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg)
    {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    0 < gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  rw [gtsCumulant_of_two_le _ _ _ _ _ _ _ hk2, hk.neg_one_pow, one_mul]
  have hΓ1 := Real.Gamma_pos_of_pos (by linarith : 0 < (k : ℝ) - βPos)
  have hΓ2 := Real.Gamma_pos_of_pos (by linarith : 0 < (k : ℝ) - βNeg)
  rcases hα with hp | hn
  · exact add_pos_of_pos_of_nonneg (div_pos (mul_pos hp hΓ1) (Real.rpow_pos_of_pos hlamPos _))
      (div_nonneg (mul_nonneg hαNeg hΓ2.le) (Real.rpow_pos_of_pos hlamNeg _).le)
  · exact add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg hαPos hΓ1.le) (Real.rpow_pos_of_pos hlamPos _).le)
      (div_pos (mul_pos hn hΓ2) (Real.rpow_pos_of_pos hlamNeg _))

/-- Nonnegativity of the variance cumulant $\kappa_2$. -/
theorem gtsCumulant_two_nonneg {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    0 ≤ gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2 :=
  gtsCumulant_even_nonneg hβPos hβNeg hαPos hαNeg hlamPos hlamNeg even_two

/-- Strict positivity of $\kappa_2$ when $\alpha_+ > 0 \lor \alpha_- > 0$. -/
theorem gtsCumulant_two_pos {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg) :
    0 < gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2 :=
  gtsCumulant_even_pos hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα even_two two_ne_zero

/-- Location-shift invariance of $\kappa_k$ for $k \neq 1$ and linear shift of $\kappa_1$. -/
theorem gtsCumulant_shift (μ c βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (k : ℕ) :
    gtsCumulant (μ + c) βPos βNeg αPos αNeg lamPos lamNeg k =
      (if k = 1 then c else 0) + gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  rcases k with _ | _ | m <;> [simp; (simp [gtsCumulant_one]; ring); simp [gtsCumulant]]

/-- Linear time-scaling of GTS cumulants under $(t\mu, t\alpha_+, t\alpha_-)$. -/
theorem gtsCumulant_time_scale (t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (k : ℕ) :
    gtsCumulant (t * μ) βPos βNeg (t * αPos) (t * αNeg) lamPos lamNeg k =
      t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  rcases k with _ | _ | m <;> simp only [gtsCumulant] <;> ring

/-- Homogeneous degree-$k$ spatial scaling of GTS cumulants for $c > 0$. -/
theorem gtsCumulant_spatial_scale {c : ℝ} (hc : 0 < c)
    (μ βPos βNeg αPos αNeg : ℝ) {lamPos lamNeg : ℝ} (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    {k : ℕ} (hk : 1 ≤ k) :
    gtsCumulant (c * μ) βPos βNeg (c ^ βPos * αPos) (c ^ βNeg * αNeg) (lamPos / c) (lamNeg / c) k =
      c ^ k * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, gtsCumulant_succ, gtsCumulant_succ]
  have hterm (α lam β : ℝ) (hlam : 0 < lam) :
      (c ^ β * α) * Real.Gamma (((m + 1 : ℕ) : ℝ) - β) / (lam / c) ^ (((m + 1 : ℕ) : ℝ) - β) =
        c ^ (m + 1) *
          (α * Real.Gamma (((m + 1 : ℕ) : ℝ) - β) / lam ^ (((m + 1 : ℕ) : ℝ) - β)) := by
    rw [Real.div_rpow hlam.le hc.le, div_div_eq_mul_div,
      show c ^ β * α * Real.Gamma (((m + 1 : ℕ) : ℝ) - β) * c ^ (((m + 1 : ℕ) : ℝ) - β) =
        (c ^ β * c ^ (((m + 1 : ℕ) : ℝ) - β)) *
          (α * Real.Gamma (((m + 1 : ℕ) : ℝ) - β)) by ring,
      ← Real.rpow_add hc, add_sub_cancel, Real.rpow_natCast, mul_div_assoc]
  rw [hterm αPos lamPos βPos hlamPos, hterm αNeg lamNeg βNeg hlamNeg]
  cases m <;> simp <;> ring

/-- Closed-form $k$-th cumulant associated with `p : GTSParams`. -/
def GTSParams.cumulant (p : GTSParams) (k : ℕ) : ℝ :=
  gtsCumulant p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg k

theorem GTSParams.cumulant_def (p : GTSParams) (k : ℕ) :
    p.cumulant k = gtsCumulant p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg k := by rfl

@[simp, grind =] theorem GTSParams.cumulant_zero (p : GTSParams) : p.cumulant 0 = 0 := by rfl

/-- Nonnegativity of `p.cumulant 2` for any `p : GTSParams`. -/
theorem GTSParams.cumulant_two_nonneg (p : GTSParams) : 0 ≤ p.cumulant 2 :=
  gtsCumulant_two_nonneg p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos

/-- Strict positivity of `p.cumulant 2` when `0 < p.αPos ∨ 0 < p.αNeg`. -/
theorem GTSParams.cumulant_two_pos (p : GTSParams) (hα : 0 < p.αPos ∨ 0 < p.αNeg) :
    0 < p.cumulant 2 :=
  gtsCumulant_two_pos p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hα

/-- Theoretical skewness $\kappa_3 / \kappa_2^{3/2}$. -/
def gtsSkewness (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) : ℝ :=
  gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 3 /
    (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) ^ (3 / 2 : ℝ)

theorem gtsSkewness_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsSkewness μ βPos βNeg αPos αNeg lamPos lamNeg =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 3 /
        (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) ^ (3 / 2 : ℝ) := by rfl

/-- Theoretical kurtosis $3 + \kappa_4 / \kappa_2^2$. -/
def gtsKurtosis (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) : ℝ :=
  3 + gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 4 /
    (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) ^ 2

theorem gtsKurtosis_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsKurtosis μ βPos βNeg αPos αNeg lamPos lamNeg =
      3 + gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 4 /
        (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) ^ 2 := by rfl

/-- Theoretical excess kurtosis $\kappa_4 / \kappa_2^2$. -/
def gtsExcessKurtosis (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) : ℝ :=
  gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 4 /
    (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) ^ 2

/-- Decomposition of kurtosis as $3$ plus excess kurtosis. -/
theorem gtsKurtosis_eq_three_add_excessKurtosis (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsKurtosis μ βPos βNeg αPos αNeg lamPos lamNeg =
      3 + gtsExcessKurtosis μ βPos βNeg αPos αNeg lamPos lamNeg := by rfl

/-- Strict leptokurticity ($3 < \mathrm{kurtosis}$) for every non-degenerate GTS law. -/
theorem three_lt_gtsKurtosis {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg) :
    3 < gtsKurtosis μ βPos βNeg αPos αNeg lamPos lamNeg := by
  have hk2 := gtsCumulant_two_pos (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα
  have hk4 := gtsCumulant_even_pos (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα
    (by decide : Even 4) (by norm_num)
  rw [gtsKurtosis]; linarith [div_pos hk4 (sq_pos_of_pos hk2)]

/-- Positive scale invariance of GTS skewness. -/
theorem gtsSkewness_spatial_scale {c : ℝ} (hc : 0 < c)
    (μ βPos βNeg αPos αNeg : ℝ) {lamPos lamNeg : ℝ} (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hk2 : 0 ≤ gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) :
    gtsSkewness (c * μ) βPos βNeg (c ^ βPos * αPos) (c ^ βNeg * αNeg) (lamPos / c) (lamNeg / c) =
      gtsSkewness μ βPos βNeg αPos αNeg lamPos lamNeg := by
  rw [gtsSkewness, gtsSkewness,
    gtsCumulant_spatial_scale hc μ βPos βNeg αPos αNeg hlamPos hlamNeg (by norm_num),
    gtsCumulant_spatial_scale hc μ βPos βNeg αPos αNeg hlamPos hlamNeg (by norm_num),
    Real.mul_rpow (pow_nonneg hc.le 2) hk2,
    show (c ^ 2) ^ (3 / 2 : ℝ) = c ^ 3 by rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num]
  exact mul_div_mul_left _ _ (pow_pos hc 3).ne'

/-- Positive scale invariance of GTS kurtosis. -/
theorem gtsKurtosis_spatial_scale {c : ℝ} (hc : 0 < c)
    (μ βPos βNeg αPos αNeg : ℝ) {lamPos lamNeg : ℝ} (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsKurtosis (c * μ) βPos βNeg (c ^ βPos * αPos) (c ^ βNeg * αNeg) (lamPos / c) (lamNeg / c) =
      gtsKurtosis μ βPos βNeg αPos αNeg lamPos lamNeg := by
  rw [gtsKurtosis, gtsKurtosis,
    gtsCumulant_spatial_scale hc μ βPos βNeg αPos αNeg hlamPos hlamNeg (by norm_num),
    gtsCumulant_spatial_scale hc μ βPos βNeg αPos αNeg hlamPos hlamNeg (by norm_num),
    mul_pow, ← pow_mul]
  congr 1; exact mul_div_mul_left _ _ (pow_pos hc 4).ne'

/-- Theoretical skewness associated with `p : GTSParams`. -/
def GTSParams.skewness (p : GTSParams) : ℝ :=
  gtsSkewness p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg
/-- Theoretical kurtosis associated with `p : GTSParams`. -/
def GTSParams.kurtosis (p : GTSParams) : ℝ :=
  gtsKurtosis p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg
/-- Theoretical excess kurtosis associated with `p : GTSParams`. -/
def GTSParams.excessKurtosis (p : GTSParams) : ℝ :=
  gtsExcessKurtosis p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg

theorem GTSParams.skewness_def (p : GTSParams) :
    p.skewness = gtsSkewness p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := by rfl
theorem GTSParams.kurtosis_def (p : GTSParams) :
    p.kurtosis = gtsKurtosis p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := by rfl
theorem GTSParams.excessKurtosis_def (p : GTSParams) :
    p.excessKurtosis = gtsExcessKurtosis p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := by rfl

/-- Strict leptokurticity ($3 < p.\mathrm{kurtosis}$) when `0 < p.αPos ∨ 0 < p.αNeg`. -/
theorem GTSParams.three_lt_kurtosis (p : GTSParams) (hα : 0 < p.αPos ∨ 0 < p.αNeg) :
    3 < p.kurtosis :=
  _root_.Papers.arxiv_2205_00586.three_lt_gtsKurtosis p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hα
end CumulantDefinitions

section ExponentialMoments
private lemma norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * z))
    (f' := fun s : ℝ ↦ z * Complex.exp ((s : ℂ) * z)) (C := ‖z‖ * Real.exp ‖z‖)
    (fun s _ ↦ by
      simpa [mul_comm] using
        ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z).cexp.hasDerivWithinAt)
    (fun s hs ↦ by
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul, abs_of_nonneg hs.1]
            exact (mul_le_mul hs.2 (Complex.abs_re_le_norm z) (abs_nonneg _) zero_le_one).trans_eq
              (one_mul _)))) (norm_nonneg z))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma ae_pos_oneSidedGTSMeasure (β α lam : ℝ) :
    ∀ᵐ x ∂(oneSidedGTSMeasure β α lam), 0 < x := by
  rw [oneSidedGTSMeasure_def,
    ae_withDensity_iff (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal]
  filter_upwards with x hx; by_contra hle
  exact hx (by rw [oneSidedGTSDensity_of_nonpos (not_lt.mp hle), ENNReal.ofReal_zero])

private lemma oneSidedGTSMeasure_eq_gtsLevyMeasure (β α lam r : ℝ) :
    oneSidedGTSMeasure β α lam = gtsLevyMeasure β 0 α 0 lam r := by
  rw [gtsLevyMeasure_eq_add_neg, oneSidedGTSMeasure_zero_intensity, Measure.map_zero, add_zero]

/-- Integrability against `gtsLevyMeasure` from positive and reflected one-sided integrability. -/
lemma integrable_gtsLevyMeasure {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    {f : ℝ → E} (h1 : Integrable f (oneSidedGTSMeasure βPos αPos lamPos))
    (h2 : Integrable (fun x ↦ f (-x)) (oneSidedGTSMeasure βNeg αNeg lamNeg)) (hf : Measurable f) :
    Integrable f (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsLevyMeasure_eq_add_neg, integrable_add_measure,
    integrable_map_measure hf.aestronglyMeasurable measurable_neg.aemeasurable]
  exact ⟨h1, h2⟩

/-- Bochner integral decomposition against `gtsLevyMeasure` into positive and reflected sides. -/
lemma integral_gtsLevyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ} {f : ℝ → E}
    (h1 : Integrable f (oneSidedGTSMeasure βPos αPos lamPos))
    (h2 : Integrable (fun x ↦ f (-x)) (oneSidedGTSMeasure βNeg αNeg lamNeg)) (hf : Measurable f) :
    ∫ y, f y ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) =
      (∫ x, f x ∂(oneSidedGTSMeasure βPos αPos lamPos)) +
        ∫ x, f (-x) ∂(oneSidedGTSMeasure βNeg αNeg lamNeg) := by
  rw [gtsLevyMeasure_eq_add_neg, integral_add_measure h1
    ((integrable_map_measure hf.aestronglyMeasurable measurable_neg.aemeasurable).mpr h2),
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]

private lemma integrable_rpow_mul_exp_oneSidedGTS_of_one_le {β α lam k θ : ℝ}
    (hβ : β < 1) (hα : 0 ≤ α) (hk : 1 ≤ k) (hθ : θ < lam) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (θ * x)) (oneSidedGTSMeasure β α lam) := by
  rw [oneSidedGTSMeasure_eq_gtsLevyMeasure β α lam (|θ| + 1)]
  exact (integrable_abs_rpow_mul_exp_abs_gtsLevyMeasure hβ (by norm_num) hα le_rfl hk
    (lt_min hθ (by linarith [le_abs_self θ]))).congr
    (by filter_upwards [oneSidedGTSMeasure_eq_gtsLevyMeasure β α lam (|θ| + 1) ▸
          ae_pos_oneSidedGTSMeasure β α lam] with x hx
        rw [abs_of_pos hx])

private lemma integrable_x_mul_exp_oneSidedGTSMeasure {β α lam r : ℝ}
    (hβ : β < 1) (hα : 0 ≤ α) (hr : r < lam) :
    Integrable (fun x : ℝ ↦ x * Real.exp (r * x)) (oneSidedGTSMeasure β α lam) :=
  (integrable_rpow_mul_exp_oneSidedGTS_of_one_le hβ hα le_rfl hr).congr
    (by filter_upwards [ae_pos_oneSidedGTSMeasure β α lam] with x hx
        rw [abs_of_pos hx, Real.rpow_one])

private lemma integrable_oneSidedGTS_of_Ioo_Ici {E : Type*} [NormedAddCommGroup E]
    {β α lam : ℝ} (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) {f : ℝ → E}
    (h1 : IntegrableOn f (Ioo 0 1) (oneSidedGTSMeasure β α lam))
    (h2 : IntegrableOn f (Ici 1) (oneSidedGTSMeasure β α lam)) :
    Integrable f (oneSidedGTSMeasure β α lam) := by
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam
  have huniv : (univ : Set ℝ) = Iic 0 ∪ (Ioo 0 1 ∪ Ici 1) := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
    exact if h0 : x ≤ 0 then Or.inl h0 else if h1 : x < 1 then Or.inr (Or.inl ⟨not_le.mp h0, h1⟩)
      else Or.inr (Or.inr (not_lt.mp h1))
  rw [← integrableOn_univ, huniv, integrableOn_union, integrableOn_union]
  exact ⟨by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hQ.1.2]; exact integrable_zero_measure,
    h1, h2⟩

/-- Complex exponential-compensation integrability on `{z | z.re < lam}` under
`oneSidedGTSMeasure`. -/
lemma integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt {β α lam : ℝ}
    (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) {z : ℂ} (hz : z.re < lam) :
    Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) - 1) (oneSidedGTSMeasure β α lam) := by
  let Q := oneSidedGTSMeasure β α lam
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam
  have hid_Ioo : IntegrableOn (fun x : ℝ ↦ x) (Ioo 0 1) Q :=
    ⟨measurable_id.aestronglyMeasurable, (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal hx.1.le]).trans_lt hQ.2⟩
  have hIoo : IntegrableOn (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) - 1) (Ioo 0 1) Q := by
    refine (hid_Ioo.const_mul (‖z‖ * Real.exp ‖z‖)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine (norm_cexp_sub_one_le (z * (x : ℂ))).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (norm_nonneg z) hx.2.le))
      (mul_nonneg (norm_nonneg z) hx.1.le)).trans_eq (by ring)
  have hfin_Ici : Q (Ici 1) < ∞ := (measure_mono fun x hx ↦ by
    have hx' : 1 ≤ x := hx
    rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx')]; exact hx').trans_lt
    (hQ.1.1.measure_norm_ge_lt_top (r := 1) zero_lt_one)
  have hIci : IntegrableOn (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) - 1) (Ici 1) Q := by
    have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (z.re * x)) (Ici 1) Q := by
      refine (integrable_rpow_mul_exp_oneSidedGTS_of_one_le hβ hα le_rfl hz).integrableOn.mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have hx1 : 1 ≤ x := hx
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), abs_of_pos (zero_lt_one.trans_le hx1),
        Real.rpow_one]
      exact le_mul_of_one_le_left (Real.exp_nonneg _) hx1
    refine (hexp.add (integrableOn_const (C := (1 : ℝ)) (hs := hfin_Ici.ne))).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ (norm_sub_le _ 1).trans (by
        rw [Complex.norm_exp, norm_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]; rfl))
  exact integrable_oneSidedGTS_of_Ioo_Ici hβ hα hlam hIoo hIci

private lemma integrable_exp_sub_one_oneSidedGTSMeasure {β α lam θ : ℝ}
    (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) (hθ : θ < lam) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x) - 1) (oneSidedGTSMeasure β α lam) :=
  (Complex.reCLM.integrable_comp (integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβ hα hlam
    (z := (θ : ℂ)) (by simpa using hθ))).congr (ae_of_all _ fun x ↦ by
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [Complex.sub_re, Complex.one_re, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.ofReal_re])

/-- Analytic continuation of the one-sided GTS Lévy integral to `{z : ℂ | z.re < lam}`. -/
def oneSidedGTSComplexExp (β α lam : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (Complex.exp (z * (x : ℂ)) - 1) ∂(oneSidedGTSMeasure β α lam)

private lemma differentiableOn_oneSidedGTSComplexExp {β α lam : ℝ}
    (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) :
    DifferentiableOn ℂ (oneSidedGTSComplexExp β α lam) {z : ℂ | z.re < lam} := by
  intro z₀ hz₀; have hz₀_lt : z₀.re < lam := hz₀
  let r : ℝ := (z₀.re + lam) / 2; let δ : ℝ := (lam - z₀.re) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun x : ℝ ↦ x * Real.exp (r * x))
    (F := fun z : ℂ ↦ fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) - 1)
    (F' := fun z : ℂ ↦ fun x : ℝ ↦ (x : ℂ) * Complex.exp (z * (x : ℂ)))
    (Metric.ball_mem_nhds z₀ hδ) (.of_forall fun _ ↦ by fun_prop)
    (integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβ hα hlam hz₀_lt) (by fun_prop)
    (by filter_upwards [ae_pos_oneSidedGTSMeasure β α lam] with x hx z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hre : z.re ≤ r := by
          have := (le_abs_self (z.re - z₀.re)).trans
            (by simpa using Complex.abs_re_le_norm (z - z₀))
          dsimp [r, δ] at hz ⊢; linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre hx.le)) hx.le)
    (integrable_x_mul_exp_oneSidedGTSMeasure hβ hα (by dsimp [r]; linarith))
    (ae_of_all _ fun x z _ ↦ by
      simpa [mul_comm] using (((hasDerivAt_id z).mul_const (x : ℂ)).cexp).sub_const (1 : ℂ))).2
    |>.differentiableAt.differentiableWithinAt

private lemma ae_prmGood_oneSidedGTS_of_pos {β α lam : ℝ}
    (hβ : β < 1) (hα : 0 < α) (hlam : 0 < lam) :
    ∀ᵐ ω ∂((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure β α lam)).poissonLaw,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ := by
  let Q := oneSidedGTSMeasure β α lam
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα.le hlam
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let B : Set (Measure (ℝ × ℝ)) :=
    {ω | ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞}
  have hB : MeasurableSet B := by
    rw [show B = ⋂ n : ℕ, {ω | ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞}
      by ext ω; simp [B]]
    refine MeasurableSet.iInter fun n ↦ measurableSet_lt ?_ measurable_const
    have hI : MeasurableSet (Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ)) :=
      measurableSet_Ioc.prod measurableSet_Ioi
    simpa only [lintegral_indicator hI, Function.comp_def] using
      Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hI)
  let ψ : ℝ := ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x)) ∂Q
  have hψ_pos : 0 < ψ := by
    have hint1 : Integrable (fun x : ℝ ↦ 1 - Real.exp (-x)) (Q.restrict (Ioi 0)) :=
      ((integrable_exp_sub_one_oneSidedGTSMeasure (θ := -1) hβ hα.le hlam
        (by linarith)).neg.congr (ae_of_all _ fun x ↦ by simp)).restrict
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hx.out]))) hint1]
    refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr
      (sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))), hx⟩)
    dsimp only [Q]; rw [oneSidedGTSMeasure_def, withDensity_apply _ measurableSet_Ioi,
      lintegral_pos_iff_support (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal,
      Measure.restrict_apply
        (measurableSet_support (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal)]
    exact (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ))).trans_le
      (measure_mono (μ := volume) fun x hx ↦ ⟨fun h0 ↦ (ENNReal.ofReal_pos.mpr
        (by rw [oneSidedGTSDensity_of_pos hα.le hx]
            exact div_pos (mul_pos hα (Real.exp_pos _)) (Real.rpow_pos_of_pos hx _))).ne' h0, hx⟩)
  have hle_exp (t : ℝ) (ht : 0 ≤ t) : P.real Bᶜ ≤ Real.exp (-t * ψ) := by
    classical
    have hm := (isSubordinator_prmSubordinator hQ).1.measurable_eval ht
    have hint : Integrable (fun ω : Measure (ℝ × ℝ) ↦ Real.exp (-1 * prmSubordinator Q t ω)) P :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          linarith [prmSubordinator_nonneg Q t ω])
    calc P.real Bᶜ = ∫ _ in Bᶜ, (1 : ℝ) ∂P := by simp [Measure.real]
      _ ≤ ∫ ω in Bᶜ, Real.exp (-1 * prmSubordinator Q t ω) ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _)) hint.integrableOn
            hB.compl fun ω hω ↦ by
              have hprm0 : prmSubordinator Q t ω = 0 := by
                dsimp only [Q] at *; rw [prmSubordinator_def, ite_eq_right_iff]
                intro hc; exact absurd hc.2.2 hω
              simp [hprm0]
      _ ≤ ∫ ω, Real.exp (-1 * prmSubordinator Q t ω) ∂P :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      _ = Real.exp (-t * ψ) := by simpa [ψ] using laplace_prmSubordinator hQ ht zero_le_one
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ψ) atTop atTop :=
    Tendsto.atTop_mul_const hψ_pos tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ -(n : ℝ) * ψ) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp h1).congr fun n ↦ by simp [neg_mul]
  rw [ae_iff]; exact (measureReal_eq_zero_iff (measure_ne_top P Bᶜ)).mp (le_antisymm (ge_of_tendsto
    (Real.tendsto_exp_atBot.comp hlim) (.of_forall fun n : ℕ ↦ hle_exp n (Nat.cast_nonneg n)))
    measureReal_nonneg)

/-- For all `t ≥ 0`, `β < 1`, `0 ≤ α`, `0 < lam`, and `θ < lam`, `oneSidedGTSLaw t β α lam`
admits finite exponential moment at `θ`. -/
theorem mem_integrableExpSet_oneSidedGTSLaw {t β α lam θ : ℝ}
    (ht : 0 ≤ t) (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) (hθ : θ < lam) :
    θ ∈ integrableExpSet id (oneSidedGTSLaw t β α lam) := by
  simp only [integrableExpSet, mem_ofPred_eq, id_eq]
  have hprob := isProbabilityMeasure_oneSidedGTSLaw ht hβ hα hlam
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hdir : oneSidedGTSLaw t β 0 lam = Measure.dirac 0 := by
      refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
      rw [charFun_oneSidedGTSLaw ht hβ le_rfl hlam ξ, charFun_dirac,
        oneSidedGTSMeasure_zero_intensity]
      simp
    rw [hdir]; exact integrable_dirac' (by fun_prop) (by simp)
  rcases le_or_gt θ 0 with hθ0 | hθ_pos
  · refine TauCeti.integrable_exp_mul_of_ge θ 0 hθ0 aemeasurable_id ?_
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_le.mp hx)
      (oneSidedGTSLaw_Iio_zero ht hβ hα_pos.le hlam)
  · let Q := oneSidedGTSMeasure β α lam
    have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα_pos.le hlam
    let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod Q
    let P := Λ.poissonLaw
    have hPRM : TauCeti.Probability.IsPoissonRandomMeasure P id Λ :=
      TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
        fun _ ↦ Measure.laplaceFunctional_poissonLaw Λ
    let R : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ)
    let m (n : ℕ) : ℕ := n * 2 ^ n
    let a (n : ℕ) (i : Fin (m n)) : ℝ := ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let b (n : ℕ) (i : Fin (m n)) : ℝ := ((i.1 + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let B (n : ℕ) (i : Fin (m n)) : Set ℝ := Ico (a n i) (b n i)
    let A (n : ℕ) (i : Fin (m n)) : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ B n i
    have hA_meas (n : ℕ) (i : Fin (m n)) : MeasurableSet (A n i) :=
      measurableSet_Ioc.prod measurableSet_Ico
    have ha_pos (n : ℕ) (i : Fin (m n)) : 0 < a n i := by dsimp [a]; positivity
    have hB_fin (n : ℕ) (i : Fin (m n)) : Q (B n i) < ∞ :=
      (measure_mono fun x hx ↦ by
        rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos ((ha_pos n i).trans_le hx.1)]; exact hx.1)
        |>.trans_lt (hQ.1.1.measure_norm_ge_lt_top (r := a n i) (ha_pos n i))
    have hA_fin (n : ℕ) (i : Fin (m n)) : Λ (A n i) < ∞ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top ((Measure.restrict_le_self (μ := volume)
        (s := Ioi 0) (Ioc 0 t)).trans_lt measure_Ioc_lt_top) (hB_fin n i)
    have hB_disj (n : ℕ) : Pairwise (Disjoint on B n) := by
      intro i j hij; rw [Function.onFun, disjoint_left]; intro x hxi hxj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have : b n i ≤ a n j := div_le_div_of_nonneg_right
          (by exact_mod_cast (show i.1 + 2 ≤ j.1 + 1 by omega)) (by positivity)
        linarith [hxi.1, hxi.2, hxj.1, hxj.2]
      · have : b n j ≤ a n i := div_le_div_of_nonneg_right
          (by exact_mod_cast (show j.1 + 2 ≤ i.1 + 1 by omega)) (by positivity)
        linarith [hxi.1, hxi.2, hxj.1, hxj.2]
    have hA_disj (n : ℕ) : Pairwise (Disjoint on A n) :=
      fun _ _ hij ↦ (hB_disj n hij).set_prod_right _ _
    let g (n : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
      ∑ i : Fin (m n), (A n i).indicator (fun _ ↦ ENNReal.ofReal (a n i)) p
    have hg_meas (n : ℕ) : Measurable (g n) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hA_meas n i)
    have hg_eq_of_mem {n : ℕ} {p : ℝ × ℝ} {i : Fin (m n)} (hi : p ∈ A n i) :
        g n p = ENNReal.ofReal (a n i) := by
      dsimp only [g]
      rw [Finset.sum_eq_single i
        (f := fun j : Fin (m n) ↦ (A n j).indicator (fun _ ↦ ENNReal.ofReal (a n j)) p)
        (fun j _ hji ↦ indicator_of_notMem (disjoint_left.mp (hA_disj n hji.symm) hi) _)
        (fun h ↦ absurd (Finset.mem_univ i) h), indicator_of_mem hi]
    have hg_le (n : ℕ) (p : ℝ × ℝ) : g n p ≤ R.indicator (fun q ↦ ENNReal.ofReal q.2) p := by
      by_cases hex : ∃ i : Fin (m n), p ∈ A n i
      · obtain ⟨i, hi⟩ := hex
        rw [hg_eq_of_mem hi, indicator_of_mem (s := R) ⟨hi.1, (ha_pos n i).trans_le hi.2.1⟩]
        exact ENNReal.ofReal_le_ofReal hi.2.1
      · push Not at hex; simp [g, Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hex i) _]
    have hg_mono (n : ℕ) (p : ℝ × ℝ) : g n p ≤ g (n + 1) p := by
      by_cases hex : ∃ i : Fin (m n), p ∈ A n i
      · obtain ⟨i, hi⟩ := hex; rw [hg_eq_of_mem hi]
        have hm_bound : 2 * m n + 2 ≤ m (n + 1) := by
          dsimp [m]; rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := n)]
        let i₁ : Fin (m (n + 1)) := ⟨2 * i.1 + 1, by have := i.2; omega⟩
        let i₂ : Fin (m (n + 1)) := ⟨2 * i.1 + 2, by have := i.2; omega⟩
        have ha1 : a (n + 1) i₁ = a n i := by dsimp [a, i₁]; rw [pow_succ]; push_cast; ring
        have hb1 : b (n + 1) i₁ = a (n + 1) i₂ := by dsimp [a, b, i₁, i₂]
        have hb2 : b (n + 1) i₂ = b n i := by dsimp [b, i₂]; rw [pow_succ]; push_cast; ring
        by_cases hmid : p.2 < a (n + 1) i₂
        · rw [hg_eq_of_mem (i := i₁) ⟨hi.1, ha1 ▸ hi.2.1, hb1 ▸ hmid⟩, ha1]
        · rw [hg_eq_of_mem (i := i₂) ⟨hi.1, not_lt.mp hmid, hb2 ▸ hi.2.2⟩, ← hb1, ← ha1]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            (Nat.cast_le (α := ℝ).mpr (by omega : 2 * i.1 + 1 + 1 ≤ 2 * i.1 + 1 + 2))
            (pow_nonneg zero_le_two _))
      · push Not at hex; simp [g, Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hex i) _]
    have hg_tendsto (p : ℝ × ℝ) :
        Tendsto (fun n ↦ g n p) atTop (𝓝 (R.indicator (fun q ↦ ENNReal.ofReal q.2) p)) := by
      by_cases hp : p ∈ R
      · rw [indicator_of_mem hp]; obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / p.2) p.2)
        have hsub_lim : Tendsto (fun n : ℕ ↦ p.2 - (1 / 2 : ℝ) ^ n) atTop (𝓝 p.2) := by
          simpa using tendsto_const_nhds.sub
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub_lim) tendsto_const_nhds
          (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
          (.of_forall fun n ↦ by simpa [indicator_of_mem hp] using hg_le n p)
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hn_lt_2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have h1_le : 1 ≤ (2 : ℝ) ^ n * p.2 := ((div_lt_iff₀ hp.2).mp ((le_max_left _ _).trans_lt
          (hN.trans ((Nat.cast_lt.mpr (by omega : N < n)).trans hn_lt_2n)))).le
        have h_lt_m : (2 : ℝ) ^ n * p.2 < ((m n + 1 : ℕ) : ℝ) := by
          dsimp [m]; push_cast
          linarith [mul_le_mul_of_nonneg_left (((le_max_right _ _).trans_lt hN).le.trans
            (Nat.cast_le.mpr (by omega : N ≤ n))) h2n_pos.le]
        let c : ℕ := ⌊(2 : ℝ) ^ n * p.2⌋₊
        have hc1 : 1 ≤ c := (Nat.le_floor_iff (by positivity)).mpr (by simpa using h1_le)
        have hcm : c ≤ m n := Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr h_lt_m)
        let idx : Fin (m n) := ⟨c - 1, by omega⟩
        have hk1 : ((idx.1 + 1 : ℕ) : ℝ) = (c : ℝ) := by
          exact_mod_cast (show idx.1 + 1 = c by dsimp [idx]; omega)
        have hk2 : ((idx.1 + 2 : ℕ) : ℝ) = (c : ℝ) + 1 := by
          exact_mod_cast (show idx.1 + 2 = c + 1 by dsimp [idx]; omega)
        rw [hg_eq_of_mem (i := idx) ⟨hp.1,
          by dsimp [a]; rw [div_le_iff₀ h2n_pos, hk1]
             exact (Nat.floor_le (by positivity)).trans_eq (mul_comm _ _),
          by dsimp [b]; rw [lt_div_iff₀ h2n_pos, hk2]
             exact (mul_comm _ _).trans_lt (Nat.lt_floor_add_one _)⟩]
        exact ENNReal.ofReal_le_ofReal (by
          dsimp [a]; rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ h2n_pos, hk1]
          exact (mul_comm _ _).trans_le (Nat.lt_floor_add_one ((2 : ℝ) ^ n * p.2)).le)
      · rw [indicator_of_notMem hp]
        have hzero (n : ℕ) : g n p = 0 := Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
          (s := A n i) (fun hi : p ∈ A n i ↦ hp ⟨hi.1, (ha_pos n i).trans_le hi.2.1⟩) _
        simp_rw [hzero]; exact tendsto_const_nhds
    let S (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ p, g n p ∂ω
    have hS_meas (n : ℕ) : Measurable (S n) := Measure.measurable_lintegral (hg_meas n)
    have hS_mono : ∀ ω, Monotone (fun n ↦ S n ω) := fun ω i j hij ↦ lintegral_mono fun p ↦ by
      induction hij with | refl => exact le_rfl | step _ ih => exact ih.trans (hg_mono _ p)
    have hS_tendsto (ω : Measure (ℝ × ℝ)) :
        Tendsto (fun n ↦ S n ω) atTop (𝓝 (∫⁻ p in R, ENNReal.ofReal p.2 ∂ω)) := by
      have h := lintegral_tendsto_of_tendsto_of_monotone (μ := ω) (f := g)
        (F := R.indicator (fun p ↦ ENNReal.ofReal p.2)) (fun n ↦ (hg_meas n).aemeasurable)
        (ae_of_all _ fun p i j hij ↦ by
          induction hij with | refl => exact le_rfl | step _ ih => exact ih.trans (hg_mono _ p))
        (ae_of_all _ hg_tendsto)
      rwa [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)] at h
    have hS_sum (n : ℕ) (ω : Measure (ℝ × ℝ)) :
        S n ω = ∑ i : Fin (m n), ENNReal.ofReal (a n i) * ω (A n i) := by
      dsimp only [S, g]
      have hsum_ind (s : Finset (Fin (m n))) :
          ∫⁻ p, (∑ i ∈ s, (A n i).indicator (fun _ ↦ ENNReal.ofReal (a n i)) p) ∂ω =
            ∑ i ∈ s, ∫⁻ p, (A n i).indicator (fun _ ↦ ENNReal.ofReal (a n i)) p ∂ω := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s' hjs ih =>
          simp only [Finset.sum_insert hjs]
          rw [lintegral_add_left (measurable_const.indicator (hA_meas n j)), ih]
      rw [hsum_ind]; exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_const (hA_meas n i) _
    let X (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ := ∑ i : Fin (m n), a n i * (ω (A n i)).toReal
    have hSX_ae (n : ℕ) : (fun ω ↦ (S n ω).toReal) =ᵐ[P] X n := by
      filter_upwards [ae_all_iff.mpr fun i ↦
        (hPRM.ae_lt_top (hA_meas n i) (hA_fin n i)).mono fun _ h ↦ h.ne] with ω hω
      dsimp only [id_eq] at hω
      rw [hS_sum n ω, ENNReal.toReal_sum (f := fun i ↦ ENNReal.ofReal (a n i) * ω (A n i))
        fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hω i)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha_pos n i).le]
    have hint_Q := integrable_exp_sub_one_oneSidedGTSMeasure hβ hα_pos.le hlam hθ
    let C : ℝ := t * ∫ x in Ioi (0 : ℝ), (Real.exp (θ * x) - 1) ∂Q
    have hX_prop (n : ℕ) :
        Integrable (fun ω ↦ Real.exp (θ * X n ω)) P ∧
          ∫ ω, Real.exp (θ * X n ω) ∂P ≤ Real.exp C := by
      let PiP := Measure.pi fun i : Fin (m n) ↦ poissonMeasure (Λ (A n i)).toNNReal
      let ψ_map (v : Fin (m n) → ℝ≥0∞) : ℝ := ∑ i : Fin (m n), a n i * (v i).toReal
      have hψ_meas : Measurable ψ_map := Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (ENNReal.measurable_toReal.comp (measurable_pi_apply i))
      have hm_sum : Measurable (fun k : Fin (m n) → ℕ ↦ ∑ i : Fin (m n), a n i * (k i : ℝ)) :=
        Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul (Measurable.of_discrete.comp (measurable_pi_apply i))
      have hpi_eq : (Measure.pi fun i : Fin (m n) ↦
          if Λ (A n i) = ∞ then Measure.dirac ∞ else
            (poissonMeasure (Λ (A n i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) =
          Measure.pi fun i : Fin (m n) ↦
            (poissonMeasure (Λ (A n i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞) := by
        congr 1; funext i; exact ite_eq_right fun hc ↦ absurd hc (hA_fin n i).ne
      have hlaw_X : HasLaw (X n)
          (PiP.map (fun k : Fin (m n) → ℕ ↦ ∑ i : Fin (m n), a n i * (k i : ℝ))) P := by
        have h1 := (hasLaw_map hψ_meas.aemeasurable).comp
          (hPRM.hasLaw_eval_pi (hA_meas n) (hA_disj n))
        rw [hpi_eq, ← Measure.pi_map_pi (fun _ ↦ by fun_prop),
          Measure.map_map hψ_meas (by fun_prop)] at h1; exact h1
      have hint_pi := TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure
        (fun i : Fin (m n) ↦ (Λ (A n i)).toNNReal) (a n) θ
      refine ⟨?_, ?_⟩
      · have hint_map : Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (P.map (X n)) := by
          rw [hlaw_X.map_eq, integrable_map_measure (by fun_prop) hm_sum.aemeasurable]
          exact hint_pi
        exact (integrable_map_measure (by fun_prop) hlaw_X.aemeasurable).mp hint_map
      have hsum_le :
          (∑ i : Fin (m n), ((Λ (A n i)).toNNReal : ℝ) * (Real.exp (θ * a n i) - 1)) ≤ C := by
        have hΛ_eq (i : Fin (m n)) : ((Λ (A n i)).toNNReal : ℝ) = t * (Q (B n i)).toReal := by
          rw [show ((Λ (A n i)).toNNReal : ℝ) = (Λ (A n i)).toReal from rfl,
            Measure.prod_prod, ENNReal.toReal_mul, Measure.restrict_apply measurableSet_Ioc,
            inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]
        simp_rw [hΛ_eq, mul_assoc, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum (g := fun i : Fin (m n) ↦ ∫ x in B n i, (Real.exp (θ * x) - 1) ∂Q)
            fun i _ ↦ ?_).trans ?_) ht
        · rw [← smul_eq_mul, ← measureReal_def, ← setIntegral_const (Real.exp (θ * a n i) - 1)]
          exact setIntegral_mono_on (integrableOn_const (hs := (hB_fin n i).ne))
            hint_Q.integrableOn measurableSet_Ico fun x hx ↦ sub_le_sub_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hθ_pos.le)) 1
        · rw [← integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_Ico)
            (fun i _ j _ hij ↦ hB_disj n hij) fun _ _ ↦ hint_Q.integrableOn]
          exact setIntegral_mono_set hint_Q.integrableOn
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ_pos.le hx.le)))
            (ae_of_all _ fun x hx ↦ by
              rcases mem_iUnion₂.mp hx with ⟨i, _, hi⟩; exact (ha_pos n i).trans_le hi.1)
      have heq1 : ∫ ω, Real.exp (θ * X n ω) ∂P = ∫ x, Real.exp (θ * x) ∂(P.map (X n)) :=
        (integral_map (f := fun x : ℝ ↦ Real.exp (θ * x)) hlaw_X.aemeasurable (by fun_prop)).symm
      have heq2 : ∫ x, Real.exp (θ * x) ∂(P.map (X n)) =
          mgf (fun k : Fin (m n) → ℕ ↦ ∑ i, a n i * (k i : ℝ)) PiP θ := by
        rw [mgf, hlaw_X.map_eq, integral_map hm_sum.aemeasurable (by fun_prop)]
      rw [heq1.trans heq2, TauCeti.Probability.mgf_sum_mul_natCast_pi_poissonMeasure]
      exact Real.exp_le_exp.mpr hsum_le
    have hgood := ae_prmGood_oneSidedGTS_of_pos hβ hα_pos hlam
    have hS_fin_ae : ∀ᵐ ω ∂P, ∀ n, S n ω < ∞ := by
      filter_upwards [hgood] with ω hω n; obtain ⟨N, hN⟩ := exists_nat_ge t
      have hωN := hω N; rw [← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)] at hωN
      refine (lintegral_mono fun p ↦ ?_).trans_lt hωN
      by_cases hp : p ∈ R
      · exact (hg_le n p).trans_eq (by
          rw [indicator_of_mem hp,
            indicator_of_mem (s := Ioc 0 (N : ℝ) ×ˢ Ioi 0) ⟨⟨hp.1.1, hp.1.2.trans hN⟩, hp.2⟩])
      · exact (hg_le n p).trans (by rw [indicator_of_notMem hp]; exact bot_le)
    have hlim_lint := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
      (f := fun n ω ↦ ENNReal.ofReal (Real.exp (θ * (S n ω).toReal)))
      (F := fun ω ↦ ENNReal.ofReal (Real.exp (θ * prmSubordinator Q t ω)))
      (fun n ↦ (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hS_meas n).ennreal_toReal))).aemeasurable)
      (hS_fin_ae.mono fun ω hω i j hij ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hω j).ne (hS_mono ω hij)) hθ_pos.le)))
      (hgood.mono fun ω hω ↦ by
        classical
        obtain ⟨N, hN⟩ := exists_nat_ge t
        have ht_fin : ∫⁻ p in R, ENNReal.ofReal p.2 ∂ω < ∞ :=
          (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hN) Subset.rfl)).trans_lt (hω N)
        have hprm : prmSubordinator Q t ω = (∫⁻ p in R, ENNReal.ofReal p.2 ∂ω).toReal := by
          rw [prmSubordinator_def, ite_eq_left_iff]; intro hc; exact absurd ⟨hQ, ht, hω⟩ hc
        rw [hprm]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp
            (((ENNReal.continuousAt_toReal ht_fin.ne).tendsto.comp (hS_tendsto ω)).const_mul θ)))
    have hfin_prm : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * prmSubordinator Q t ω)) ∂P < ∞ :=
      (le_of_tendsto hlim_lint (.of_forall fun n ↦ by
        rw [lintegral_congr_ae ((hSX_ae n).mono fun ω hω ↦
            congrArg (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (θ * x))) hω),
          ← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ Real.exp (θ * X n ω))
            (hX_prop n).1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hX_prop n).2)).trans_lt ENNReal.ofReal_lt_top
    have hm_prm := (isSubordinator_prmSubordinator hQ).1.measurable_eval ht
    rw [oneSidedGTSLaw_def]
    refine integrable_map_measure (by fun_prop) hm_prm.aemeasurable |>.mpr
      ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hm_prm)).aestronglyMeasurable,
        by rw [HasFiniteIntegral]; simpa [Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using hfin_prm⟩

/-- Closed-form moment-generating function of `oneSidedGTSLaw t β α lam` for all `θ < lam`. -/
theorem mgf_id_oneSidedGTSLaw {t β α lam θ : ℝ}
    (ht : 0 ≤ t) (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) (hθ : θ < lam) :
    mgf id (oneSidedGTSLaw t β α lam) θ =
      Real.exp (t * ∫ x : ℝ, (Real.exp (θ * x) - 1) ∂(oneSidedGTSMeasure β α lam)) := by
  let Q := oneSidedGTSMeasure β α lam
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam
  have hm_prm := (isSubordinator_prmSubordinator hQ).1.measurable_eval ht
  have hmgf_nonpos : ∀ u : ℝ, u ≤ 0 →
      mgf id (oneSidedGTSLaw t β α lam) u = Real.exp (t * ∫ x : ℝ, (Real.exp (u * x) - 1) ∂Q) := by
    intro u hu
    rw [mgf, oneSidedGTSLaw_def, integral_map hm_prm.aemeasurable (by fun_prop),
      show ∫ ω, Real.exp (u * id (prmSubordinator Q t ω))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw =
        ∫ ω, Real.exp (-(-u) * prmSubordinator Q t ω)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw from
        integral_congr_ae (ae_of_all _ fun ω ↦ by simp),
      laplace_prmSubordinator hQ ht (neg_nonneg.mpr hu)]
    congr 1; dsimp only [Q]
    rw [show -t * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (- -u * x)) ∂oneSidedGTSMeasure β α lam =
        t * ∫ x in Ioi (0 : ℝ), (Real.exp (u * x) - 1) ∂oneSidedGTSMeasure β α lam by
      rw [← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp; ring,
      ← integral_indicator measurableSet_Ioi]
    exact congrArg (t * ·) (integral_congr_ae
      ((ae_pos_oneSidedGTSMeasure β α lam).mono fun x hx ↦ indicator_of_mem hx _))
  rcases le_or_gt θ 0 with hθ0 | _
  · exact hmgf_nonpos θ hθ0
  · let g (z : ℂ) : ℂ := Complex.exp ((t : ℂ) * oneSidedGTSComplexExp β α lam z)
    have hg_ana : AnalyticOnNhd ℂ g {z : ℂ | z.re < lam} :=
      (((differentiableOn_oneSidedGTSComplexExp hβ hα hlam).const_mul (t : ℂ)).cexp).analyticOnNhd
        (isOpen_lt Complex.continuous_re continuous_const)
    have hsub_lam : Iio lam ⊆ integrableExpSet id (oneSidedGTSLaw t β α lam) :=
      fun u hu ↦ mem_integrableExpSet_oneSidedGTSLaw ht hβ hα hlam hu
    have hg_eq_re (u : ℝ) (hu : u < lam) :
        g (u : ℂ) = ((Real.exp (t * ∫ x : ℝ, (Real.exp (u * x) - 1) ∂Q) : ℝ) : ℂ) := by
      dsimp only [g, oneSidedGTSComplexExp]
      have hcexp_eq : (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ)) - 1) =
          fun x : ℝ ↦ ((Real.exp (u * x) - 1 : ℝ) : ℂ) := by ext x; push_cast; rfl
      rw [hcexp_eq, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    have heq_neg : EqOn (complexMGF id (oneSidedGTSLaw t β α lam)) g {z : ℂ | z.re < 0} :=
      TauCeti.eqOn_complexMGF_of_eqOn_mgf (s := Iio 0) isOpen_Iio (convex_Iio 0)
        ((Iio_subset_Iio hlam.le).trans hsub_lam)
        (hg_ana.mono fun z hz ↦ (hz : z.re < 0).trans hlam)
        fun u hu ↦ by rw [hg_eq_re u ((hu : u < 0).trans hlam), hmgf_nonpos u (hu : u < 0).le]
    have heq_all : EqOn (complexMGF id (oneSidedGTSLaw t β α lam)) g {z : ℂ | z.re < lam} := by
      have hneg1 : (-1 : ℂ) ∈ {z : ℂ | z.re < lam} := by simp [mem_ofPred_eq]; linarith
      have hnhds : Filter.Eventually (fun z : ℂ ↦ z.re < 0) (𝓝 (-1 : ℂ)) :=
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
      exact (analyticOnNhd_complexMGF.mono fun z hz ↦
        interior_maximal hsub_lam isOpen_Iio hz).eqOn_of_preconnected_of_frequently_eq
        hg_ana ((convex_Iio lam).linear_preimage Complex.reLm).isPreconnected hneg1
        ((hnhds.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz ↦ heq_neg hz)
    have hθ_eq := heq_all (show (θ : ℂ) ∈ {z : ℂ | z.re < lam} by simpa using hθ)
    rw [complexMGF_ofReal, hg_eq_re θ hθ] at hθ_eq; exact Complex.ofReal_injective hθ_eq

private lemma integrable_exp_mul_map_neg {ν : Measure ℝ} {θ : ℝ}
    (h : Integrable (fun x : ℝ ↦ Real.exp ((-θ) * x)) ν) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (ν.map Neg.neg) := by
  rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
  exact h.congr (ae_of_all _ fun x ↦ by dsimp only [Function.comp_def]; ring_nf)

private lemma integrable_exp_mul_conv {ν₁ ν₂ : Measure ℝ} {θ : ℝ}
    (h₁ : Integrable (fun x : ℝ ↦ Real.exp (θ * x)) ν₁)
    (h₂ : Integrable (fun x : ℝ ↦ Real.exp (θ * x)) ν₂) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (ν₁ ∗ ν₂) := by
  rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (h₁.mul_prod h₂).congr (ae_of_all _ fun p ↦ by
    dsimp only [Function.comp_def]; rw [mul_add, Real.exp_add])

/-- For all `t ≥ 0` and `θ ∈ (-lamNeg, lamPos)`, `gtsTimeMeasure` has finite exponential moment
at `θ`. -/
theorem mem_integrableExpSet_gtsTimeMeasure {t μ βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hθ : θ ∈ Ioo (-lamNeg) lamPos) :
    θ ∈ integrableExpSet id (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) := by
  simp only [integrableExpSet, mem_ofPred_eq, id_eq]
  rw [gtsTimeMeasure_eq_conv ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg]
  have := isProbabilityMeasure_oneSidedGTSLaw ht hβPos hαPos hlamPos
  have := isProbabilityMeasure_oneSidedGTSLaw ht hβNeg hαNeg hlamNeg
  have := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable
    (μ := oneSidedGTSLaw t βNeg αNeg lamNeg)).mpr inferInstance
  exact integrable_exp_mul_conv (integrable_dirac (a := t * μ) (by simp))
    (integrable_exp_mul_conv
      (mem_integrableExpSet_oneSidedGTSLaw ht hβPos hαPos hlamPos hθ.2)
      (integrable_exp_mul_map_neg
        (mem_integrableExpSet_oneSidedGTSLaw ht hβNeg hαNeg hlamNeg (by linarith [hθ.1]))))

/-- Closed-form moment-generating function of `gtsTimeMeasure` on `(-lamNeg, lamPos)`. -/
theorem mgf_id_gtsTimeMeasure {t μ βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hθ : θ ∈ Ioo (-lamNeg) lamPos) :
    mgf id (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) θ =
      Real.exp (t * (θ * μ +
        ∫ y : ℝ, (Real.exp (θ * y) - 1) ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg))) := by
  have := isProbabilityMeasure_oneSidedGTSLaw ht hβPos hαPos hlamPos
  have := isProbabilityMeasure_oneSidedGTSLaw ht hβNeg hαNeg hlamNeg
  have := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable
    (μ := oneSidedGTSLaw t βNeg αNeg lamNeg)).mpr inferInstance
  rw [gtsTimeMeasure_eq_conv ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg,
    TauCeti.mgf_id_conv, TauCeti.mgf_id_conv, Pi.mul_apply, Pi.mul_apply]
  have hdir : mgf id (Measure.dirac (t * μ)) θ = Real.exp (θ * (t * μ)) := by
    rw [mgf, integral_dirac]; simp
  have hneg : mgf id ((oneSidedGTSLaw t βNeg αNeg lamNeg).map Neg.neg) θ =
      mgf id (oneSidedGTSLaw t βNeg αNeg lamNeg) (-θ) := by
    rw [mgf, mgf, integral_map measurable_neg.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_neg, neg_mul])
  rw [hdir, hneg, mgf_id_oneSidedGTSLaw ht hβPos hαPos hlamPos hθ.2,
    mgf_id_oneSidedGTSLaw ht hβNeg hαNeg hlamNeg (θ := -θ) (by linarith [hθ.1]),
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hint_pos := integrable_exp_sub_one_oneSidedGTSMeasure hβPos hαPos hlamPos hθ.2
  have hint_neg := integrable_exp_sub_one_oneSidedGTSMeasure hβNeg hαNeg hlamNeg
    (θ := -θ) (by linarith [hθ.1])
  rw [integral_gtsLevyMeasure hint_pos
      (hint_neg.congr (ae_of_all _ fun x ↦ by ring_nf)) (by fun_prop),
    show (∫ x : ℝ, (Real.exp (θ * (-x)) - 1) ∂(oneSidedGTSMeasure βNeg αNeg lamNeg)) =
      ∫ x : ℝ, (Real.exp ((-θ) * x) - 1) ∂(oneSidedGTSMeasure βNeg αNeg lamNeg) from
      integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)]
  ring

/-- Closed-form cumulant-generating function of `gtsTimeMeasure` on `(-lamNeg, lamPos)`. -/
theorem cgf_id_gtsTimeMeasure {t μ βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hθ : θ ∈ Ioo (-lamNeg) lamPos) :
    cgf id (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) θ =
      t * (θ * μ +
        ∫ y : ℝ, (Real.exp (θ * y) - 1) ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg)) := by
  rw [cgf, mgf_id_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ, Real.log_exp]

/-- Exponential moment integrability of `gtsMeasure` on `(-lamNeg, lamPos)`. -/
theorem mem_integrableExpSet_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hθ : θ ∈ Ioo (-lamNeg) lamPos) :
    θ ∈ integrableExpSet id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsMeasure_def]
  exact mem_integrableExpSet_gtsTimeMeasure zero_le_one hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ

/-- Containment of `(-lamNeg, lamPos)` in the interior of `integrableExpSet id (gtsMeasure ...)`. -/
theorem Ioo_subset_interior_integrableExpSet_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Ioo (-lamNeg) lamPos ⊆
      interior (integrableExpSet id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) :=
  interior_maximal
    (fun _ hθ ↦ mem_integrableExpSet_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ)
    isOpen_Ioo

/-- `0` lies in the interior of `integrableExpSet id (gtsMeasure ...)`. -/
theorem zero_mem_interior_integrableExpSet_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    (0 : ℝ) ∈ interior (integrableExpSet id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) :=
  Ioo_subset_interior_integrableExpSet_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
    ⟨neg_lt_zero.mpr hlamNeg, hlamPos⟩

/-- Closed-form moment-generating function of `gtsMeasure` on `(-lamNeg, lamPos)`. -/
theorem mgf_id_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hθ : θ ∈ Ioo (-lamNeg) lamPos) :
    mgf id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) θ =
      Real.exp (θ * μ +
        ∫ y : ℝ, (Real.exp (θ * y) - 1) ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg)) := by
  rw [gtsMeasure_def]
  simpa using mgf_id_gtsTimeMeasure zero_le_one hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ

/-- Closed-form cumulant-generating function of `gtsMeasure` on `(-lamNeg, lamPos)`. -/
theorem cgf_id_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hθ : θ ∈ Ioo (-lamNeg) lamPos) :
    cgf id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) θ =
      θ * μ +
        ∫ y : ℝ, (Real.exp (θ * y) - 1) ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsMeasure_def]
  simpa using cgf_id_gtsTimeMeasure zero_le_one hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ
end ExponentialMoments

section AnalyticAndCumulants
/-- Analytic continuation of the GTS characteristic exponent to `-lamNeg < z.re < lamPos`. -/
def gtsComplexExp (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (z : ℂ) : ℂ :=
  z * (μ : ℂ) +
    ∫ y : ℝ, (Complex.exp (z * (y : ℂ)) - 1) ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg)

@[simp, grind =] theorem gtsComplexExp_zero (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg 0 = 0 := by simp [gtsComplexExp]

/-- Restriction of `gtsComplexExp` to the imaginary axis recovers `gtsCharExp`. -/
theorem gtsComplexExp_I_mul (μ βPos βNeg αPos αNeg lamPos lamNeg ξ : ℝ) :
    gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg (Complex.I * ξ) =
      gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ := by
  rw [gtsComplexExp, gtsCharExp_def, pureJumpCharExp_def]
  exact congrArg₂ (· + ·) (by ring) (integral_congr_ae (ae_of_all _ fun y ↦ by ring_nf))

/-- Decomposition of `gtsComplexExp` on the strip `-lamNeg < z.re < lamPos`. -/
theorem gtsComplexExp_eq_add {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) {z : ℂ} (hz : z.re ∈ Ioo (-lamNeg) lamPos) :
    gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg z =
      z * (μ : ℂ) + oneSidedGTSComplexExp βPos αPos lamPos z +
        oneSidedGTSComplexExp βNeg αNeg lamNeg (-z) := by
  have hint_pos := integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβPos hαPos hlamPos hz.2
  have hint_neg := integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβNeg hαNeg hlamNeg
    (z := -z) (by simp; linarith [hz.1])
  rw [gtsComplexExp, integral_gtsLevyMeasure hint_pos
      (hint_neg.congr (ae_of_all _ fun x ↦ by push_cast; ring_nf)) (by fun_prop),
    oneSidedGTSComplexExp, oneSidedGTSComplexExp,
    show (∫ x : ℝ, (Complex.exp (z * ((-x : ℝ) : ℂ)) - 1) ∂(oneSidedGTSMeasure βNeg αNeg lamNeg)) =
      ∫ x : ℝ, (Complex.exp ((-z) * (x : ℂ)) - 1) ∂(oneSidedGTSMeasure βNeg αNeg lamNeg) from
      integral_congr_ae (ae_of_all _ fun x ↦ by push_cast; ring_nf)]
  ring

/-- Complex differentiability of `gtsComplexExp` on the open strip `{z | z.re ∈ (-lamNeg, lamPos)}`.
-/
theorem differentiableOn_gtsComplexExp {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    DifferentiableOn ℂ (gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg)
      {z : ℂ | z.re ∈ Ioo (-lamNeg) lamPos} := by
  have h1 : DifferentiableOn ℂ (oneSidedGTSComplexExp βPos αPos lamPos)
      {z : ℂ | z.re ∈ Ioo (-lamNeg) lamPos} :=
    (differentiableOn_oneSidedGTSComplexExp hβPos hαPos hlamPos).mono fun _ hz ↦ hz.2
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ oneSidedGTSComplexExp βNeg αNeg lamNeg (-z))
      {z : ℂ | z.re ∈ Ioo (-lamNeg) lamPos} :=
    (differentiableOn_oneSidedGTSComplexExp hβNeg hαNeg hlamNeg).comp
      differentiable_neg.differentiableOn fun _ hz ↦ by simp; linarith [hz.1]
  exact (((differentiable_id.mul_const (μ : ℂ)).differentiableOn.add h1).add h2).congr
    fun z hz ↦ gtsComplexExp_eq_add hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hz

/-- Complex differentiability of `gtsComplexExp` on `Metric.ball 0 (min lamPos lamNeg)`. -/
theorem differentiableOn_gtsComplexExp_ball {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    DifferentiableOn ℂ (gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg)
      (Metric.ball (0 : ℂ) (min lamPos lamNeg)) := by
  refine (differentiableOn_gtsComplexExp hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).mono fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  have habs := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)
  exact ⟨by linarith [min_le_right lamPos lamNeg], by linarith [min_le_left lamPos lamNeg]⟩

/-- Agreement of `gtsComplexExp` with `cgf id (gtsMeasure ...)` on the real interval
`(-lamNeg, lamPos)`. -/
theorem gtsComplexExp_ofReal {μ βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hθ : θ ∈ Ioo (-lamNeg) lamPos) :
    gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg θ =
      ((cgf id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) θ : ℝ) : ℂ) := by
  rw [gtsComplexExp, cgf_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ]
  have hcexp_eq : (fun y : ℝ ↦ Complex.exp ((θ : ℂ) * (y : ℂ)) - 1) =
      fun y : ℝ ↦ ((Real.exp (θ * y) - 1 : ℝ) : ℂ) := by ext y; push_cast; rfl
  rw [hcexp_eq, integral_complex_ofReal]; push_cast; ring

private lemma norm_cexp_mul_le_of_ball {z z₀ : ℂ} {δ M : ℝ}
    (hM_eq : ‖z₀‖ + δ = M) (hz : z ∈ Metric.ball z₀ δ) (y : ℝ) :
    ‖Complex.exp (z * (y : ℂ))‖ ≤ Real.exp (M * |y|) := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzM : ‖z‖ ≤ M := (by calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
    _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ δ + ‖z₀‖ := by linarith
    _ = M := by linarith)
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul ((Complex.abs_re_le_norm z).trans hzM) le_rfl (abs_nonneg y)
      ((norm_nonneg z).trans hzM)))

private lemma hasDerivAt_integral_gtsLevy_ball {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    {F F' : ℂ → ℝ → ℂ} {k : ℝ} (hk : 1 ≤ k)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) (min lamPos lamNeg))
    (hF_meas : ∀ z, Measurable (F z)) (hF'_meas : Measurable (F' z₀))
    (hint0 : Integrable (F z₀) (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg))
    (hbound : ∀ y : ℝ, ∀ z : ℂ, ‖z - z₀‖ < (min lamPos lamNeg - ‖z₀‖) / 2 →
      ‖F' z y‖ ≤ |y| ^ k * Real.exp (((‖z₀‖ + min lamPos lamNeg) / 2) * |y|))
    (hderiv : ∀ y : ℝ, ∀ z : ℂ, HasDerivAt (fun w ↦ F w y) (F' z y) z) :
    HasDerivAt (fun z : ℂ ↦ ∫ y : ℝ, F z y ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg))
      (∫ y : ℝ, F' z₀ y ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg)) z₀ := by
  let r : ℝ := min lamPos lamNeg; rw [Metric.mem_ball, dist_zero_right] at hz₀
  let δ : ℝ := (r - ‖z₀‖) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := (‖z₀‖ + r) / 2; have hM : M < min lamPos lamNeg := by dsimp [M, r]; linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun y : ℝ ↦ |y| ^ k * Real.exp (M * |y|))
    (Metric.ball_mem_nhds z₀ hδ) (.of_forall fun z ↦ (hF_meas z).aestronglyMeasurable) hint0
    hF'_meas.aestronglyMeasurable
    (ae_of_all _ fun y z hz ↦ hbound y z (by simpa [Metric.mem_ball, dist_eq_norm, δ, r] using hz))
    (integrable_abs_rpow_mul_exp_abs_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hk hM)
    (ae_of_all _ fun y z _ ↦ hderiv y z)).2

private lemma hasDerivAt_gtsComplexExp_ball {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) (min lamPos lamNeg)) :
    HasDerivAt (gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg)
      ((μ : ℂ) + ∫ y : ℝ, (y : ℂ) * Complex.exp (z₀ * (y : ℂ))
        ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg)) z₀ := by
  have hz₀_norm : ‖z₀‖ < min lamPos lamNeg := by
    simpa [Metric.mem_ball, dist_zero_right] using hz₀
  have hint0 : Integrable (fun y : ℝ ↦ Complex.exp (z₀ * (y : ℂ)) - 1)
      (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
    have habs := abs_lt.mp ((Complex.abs_re_le_norm z₀).trans_lt hz₀_norm)
    exact integrable_gtsLevyMeasure
      (integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβPos hαPos hlamPos
        (by linarith [habs.2, min_le_left lamPos lamNeg]))
      ((integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβNeg hαNeg hlamNeg (z := -z₀)
        (by simp; linarith [habs.1, min_le_right lamPos lamNeg])).congr
        (ae_of_all _ fun y ↦ by push_cast; ring_nf)) (by fun_prop)
  exact (by simpa using (hasDerivAt_id z₀).mul_const (μ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z * (μ : ℂ)) (μ : ℂ) z₀).add
    (hasDerivAt_integral_gtsLevy_ball hβPos hβNeg hαPos hαNeg
      (F := fun z : ℂ ↦ fun y : ℝ ↦ Complex.exp (z * (y : ℂ)) - 1)
      (F' := fun z : ℂ ↦ fun y : ℝ ↦ (y : ℂ) * Complex.exp (z * (y : ℂ))) le_rfl hz₀
      (fun _ ↦ by fun_prop) (by fun_prop) hint0
      (fun y z hz ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (norm_cexp_mul_le_of_ball
          (δ := (min lamPos lamNeg - ‖z₀‖) / 2) (M := (‖z₀‖ + min lamPos lamNeg) / 2) (by ring)
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz) y) (abs_nonneg y))
      (fun y z ↦ by
        simpa [mul_comm] using (((hasDerivAt_id z).mul_const (y : ℂ)).cexp).sub_const 1))

private lemma hasDerivAt_integral_pow_cexp_ball {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (n : ℕ) (hn : 1 ≤ n) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) (min lamPos lamNeg)) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ y : ℝ, (y : ℂ) ^ n * Complex.exp (z * (y : ℂ))
        ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg))
      (∫ y : ℝ, (y : ℂ) ^ (n + 1) * Complex.exp (z₀ * (y : ℂ))
        ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg)) z₀ := by
  have hz₀_norm : ‖z₀‖ < min lamPos lamNeg := by
    simpa [Metric.mem_ball, dist_zero_right] using hz₀
  have hint0 : Integrable (fun y : ℝ ↦ (y : ℂ) ^ n * Complex.exp (z₀ * (y : ℂ)))
      (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
    (integrable_abs_rpow_mul_exp_gtsLevyMeasure hβPos hβNeg hαPos hαNeg
      (by exact_mod_cast hn : (1 : ℝ) ≤ n) ((Complex.abs_re_le_norm z₀).trans_lt hz₀_norm)).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast,
          Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero])
  exact hasDerivAt_integral_gtsLevy_ball hβPos hβNeg hαPos hαNeg
    (F := fun z : ℂ ↦ fun y : ℝ ↦ (y : ℂ) ^ n * Complex.exp (z * (y : ℂ)))
    (F' := fun z : ℂ ↦ fun y : ℝ ↦ (y : ℂ) ^ (n + 1) * Complex.exp (z * (y : ℂ)))
    (by exact_mod_cast (by omega : 1 ≤ n + 1) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    hz₀ (fun _ ↦ by fun_prop) (by fun_prop) hint0
    (fun y z hz ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (norm_cexp_mul_le_of_ball
        (δ := (min lamPos lamNeg - ‖z₀‖) / 2) (M := (‖z₀‖ + min lamPos lamNeg) / 2) (by ring)
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz) y) (pow_nonneg (abs_nonneg y) _))
    (fun y z ↦ by
      have hd1 := (((hasDerivAt_id z).mul_const (y : ℂ)).cexp).const_mul ((y : ℂ) ^ n)
      dsimp only [id_eq] at hd1; convert hd1 using 1; rw [pow_succ]; ring)

/-- Every $k$-th complex derivative of `gtsComplexExp` at $0$ equals $\kappa_k$. -/
theorem iteratedDeriv_gtsComplexExp_zero {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (k : ℕ) :
    iteratedDeriv k (gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg) 0 =
      (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k : ℂ) := by
  let V := gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg
  let r : ℝ := min lamPos lamNeg; have hr : 0 < r := lt_min hlamPos hlamNeg
  let G (n : ℕ) (z : ℂ) : ℂ :=
    (if n = 1 then (μ : ℂ) else 0) + ∫ y : ℝ, (y : ℂ) ^ n * Complex.exp (z * (y : ℂ)) ∂V
  have hG_ev : ∀ m : ℕ,
      iteratedDeriv (m + 1) (gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg) =ᶠ[𝓝 (0 : ℂ)]
        G (m + 1) := by
    intro m; induction m with
    | zero =>
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz; rw [iteratedDeriv_one]
      simpa [G] using
        (hasDerivAt_gtsComplexExp_ball hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hz).deriv
    | succ m ih =>
      rw [iteratedDeriv_succ]; refine (Filter.EventuallyEq.deriv ih).trans ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
      have hsum := (hasDerivAt_const z (if m + 1 = 1 then (μ : ℂ) else 0)).add
        (hasDerivAt_integral_pow_cexp_ball hβPos hβNeg hαPos hαNeg (m + 1) (by omega) hz)
      rw [zero_add] at hsum
      have hG_eq : G (m + 1) = (fun _ : ℂ ↦ if m + 1 = 1 then (μ : ℂ) else 0) +
          (fun w : ℂ ↦ ∫ y : ℝ, (y : ℂ) ^ (m + 1) * Complex.exp (w * (y : ℂ)) ∂V) := by rfl
      rw [hG_eq, hsum.deriv]; simp [G, V, Nat.add_eq_zero_iff]
  cases k with
  | zero => simp
  | succ m =>
    rw [(hG_ev m).eq_of_nhds]; dsimp only [G, V]
    have hpow : (fun y : ℝ ↦ (y : ℂ) ^ (m + 1) * Complex.exp (0 * (y : ℂ))) =
        fun y : ℝ ↦ ((y ^ (m + 1) : ℝ) : ℂ) := by ext y; simp
    rw [hpow, integral_complex_ofReal,
      gtsCumulant_succ_eq_integral_pow (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg m]
    split_ifs with h1 h2 <;> [ (push_cast; ring); omega; omega; (push_cast; ring) ]

private lemma differentiableAt_iteratedDeriv_of_contDiffOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {s : Set 𝕜}
    {n m : ℕ} (hf : ContDiffOn 𝕜 n f s) (hmn : m < n) (hs : IsOpen s) {x : 𝕜} (hx : x ∈ s) :
    DifferentiableAt 𝕜 (iteratedDeriv m f) x := by
  refine ((hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hmn) hs.uniqueDiffOn)
    |>.differentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact (iteratedDerivWithin_eq_iteratedDeriv hs.uniqueDiffOn
    ((hf.contDiffAt (hs.mem_nhds hy)).of_le (Nat.cast_le.mpr hmn.le)) hy).symm

private lemma iteratedDeriv_ofReal_eq {f : ℂ → ℂ} {g : ℝ → ℝ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) (hg : ContDiffOn ℝ ⊤ g (Ioo (-r) r))
    (hfg : ∀ θ ∈ Ioo (-r) r, f (θ : ℂ) = (g θ : ℂ)) (k : ℕ) :
    ∀ θ ∈ Ioo (-r) r, iteratedDeriv k f (θ : ℂ) = ((iteratedDeriv k g θ : ℝ) : ℂ) := by
  induction k with
  | zero => intro θ hθ; simpa using hfg θ hθ
  | succ k ih =>
    intro θ hθ; rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hθ_ball : (θ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hθ
    have hf_k := differentiableAt_iteratedDeriv_of_contDiffOn
      ((hf.contDiffOn Metric.isOpen_ball).of_le le_top : ContDiffOn ℂ (k + 1 : ℕ) f _)
      (Nat.lt_succ_self k) Metric.isOpen_ball hθ_ball
    have hg_k := differentiableAt_iteratedDeriv_of_contDiffOn
      (hg.of_le le_top : ContDiffOn ℝ (k + 1 : ℕ) g _) (Nat.lt_succ_self k) isOpen_Ioo hθ
    exact (hf_k.hasDerivAt.comp_ofReal.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx; exact (ih x hx).symm)).unique
      hg_k.hasDerivAt.ofReal_comp

/-- The $k$-th derivative at $0$ of the CGF of `gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg`
equals $\kappa_k$. -/
theorem iteratedDeriv_cgf_gtsMeasure_zero {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (k : ℕ) :
    iteratedDeriv k (cgf id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) 0 =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  let r : ℝ := min lamPos lamNeg; have hr : 0 < r := lt_min hlamPos hlamNeg
  have hsub : Ioo (-r) r ⊆ Ioo (-lamNeg) lamPos := fun θ hθ ↦
    ⟨by linarith [hθ.1, min_le_right lamPos lamNeg], by linarith [hθ.2, min_le_left lamPos lamNeg]⟩
  have h := iteratedDeriv_ofReal_eq
    (f := gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg)
    (g := cgf id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg))
    (differentiableOn_gtsComplexExp_ball hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
    ((analyticOnNhd_cgf.mono (hsub.trans
      (Ioo_subset_interior_integrableExpSet_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos
        hlamNeg))).contDiffOn isOpen_Ioo.uniqueDiffOn)
    (fun θ hθ ↦ gtsComplexExp_ofReal hβPos hβNeg hαPos hαNeg hlamPos hlamNeg (hsub hθ)) k 0
    ⟨neg_lt_zero.mpr hr, hr⟩
  rw [Complex.ofReal_zero,
    iteratedDeriv_gtsComplexExp_zero hβPos hβNeg hαPos hαNeg hlamPos hlamNeg k] at h
  exact Complex.ofReal_injective h.symm

/-- Time-scaled cumulant derivative identity for `gtsTimeMeasure` at `0`. -/
theorem iteratedDeriv_cgf_gtsTimeMeasure_zero {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (k : ℕ) :
    iteratedDeriv k (cgf id (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg)) 0 =
      t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  have hev : cgf id (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) =ᶠ[𝓝 0]
      fun θ ↦ t * cgf id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) θ := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hlamNeg, hlamPos⟩] with θ hθ
    rw [cgf_id_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ,
      cgf_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hθ]
  have hcd : ContDiffAt ℝ k (cgf id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) 0 :=
    (((analyticOnNhd_cgf.mono
      (Ioo_subset_interior_integrableExpSet_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos
        hlamNeg)).contDiffOn isOpen_Ioo.uniqueDiffOn).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hlamNeg, hlamPos⟩)).of_le le_top
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul t hcd,
    iteratedDeriv_cgf_gtsMeasure_zero hβPos hβNeg hαPos hαNeg hlamPos hlamNeg k]

/-- Canonical `ProbabilityTheory.cumulant` identity: for every $k \in \mathbb{N}$, the $k$-th
cumulant of `gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg` equals `gtsCumulant ... k`. -/
theorem cumulant_id_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (k : ℕ) :
    ProbabilityTheory.cumulant id k (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  rw [ProbabilityTheory.cumulant_def,
    iteratedDeriv_cgf_gtsMeasure_zero hβPos hβNeg hαPos hαNeg hlamPos hlamNeg k]

/-- For any real random variable $Y$ with law `gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg`,
`ProbabilityTheory.cumulant Y k P` equals `gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k`. -/
theorem cumulant_of_hasLaw_gtsMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hY : HasLaw Y (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) P) (k : ℕ) :
    ProbabilityTheory.cumulant Y k P =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  rw [← ProbabilityTheory.cumulant_id_map hY.aemeasurable k, hY.map_eq,
    cumulant_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg k]

/-- Time-scaled canonical `ProbabilityTheory.cumulant` identity for `gtsTimeMeasure`. -/
theorem cumulant_id_gtsTimeMeasure {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (k : ℕ) :
    ProbabilityTheory.cumulant id k (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) =
      t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg k := by
  rw [ProbabilityTheory.cumulant_def,
    iteratedDeriv_cgf_gtsTimeMeasure_zero ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg k]

/-- Canonical `ProbabilityTheory.cumulant` of `p.measure` equals `p.cumulant k`. -/
theorem GTSParams.probCumulant_eq_cumulant (p : GTSParams) (k : ℕ) :
    ProbabilityTheory.cumulant id k p.measure = p.cumulant k := by
  rw [GTSParams.measure_def, GTSParams.cumulant_def]
  exact cumulant_id_gtsMeasure p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos k
end AnalyticAndCumulants

section CentralMoments
/-- Mean identity $\mathbb{E}[Y] = \kappa_1$ for `gtsMeasure`. -/
theorem integral_id_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    ∫ x : ℝ, x ∂(gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1 := by
  have := isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have h1 := ProbabilityTheory.cumulant_one_eq_integral
    (zero_mem_interior_integrableExpSet_gtsMeasure (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
  rw [cumulant_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg 1] at h1
  exact h1.symm

/-- Variance identity $\mathrm{Var}(Y) = \kappa_2$ for `gtsMeasure`. -/
theorem variance_id_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    variance id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2 := by
  have := isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have h2 := ProbabilityTheory.cumulant_two_eq_variance
    (zero_mem_interior_integrableExpSet_gtsMeasure (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
  rw [cumulant_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg 2] at h2
  exact h2.symm

/-- Third central moment identity $\mathbb{E}[(Y - \mathbb{E}[Y])^3] = \kappa_3$ for `gtsMeasure`.
-/
theorem centralMoment_three_id_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    centralMoment id 3 (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 3 := by
  have := isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have h3 := ProbabilityTheory.cumulant_three_eq_centralMoment
    (zero_mem_interior_integrableExpSet_gtsMeasure (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
  rw [cumulant_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg 3] at h3
  exact h3.symm

/-- Fourth central moment identity $\mathbb{E}[(Y - \mathbb{E}[Y])^4] = \kappa_4 + 3\kappa_2^2$ for
`gtsMeasure`. -/
theorem centralMoment_four_id_gtsMeasure {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    centralMoment id 4 (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) =
      gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 4 +
        3 * (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) ^ 2 := by
  have := isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have h0 := zero_mem_interior_integrableExpSet_gtsMeasure (μ := μ)
    hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have h4 := ProbabilityTheory.cumulant_four_eq_centralMoment h0
  have h2 := ProbabilityTheory.cumulant_two_eq_centralMoment h0
  rw [cumulant_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg 2] at h2
  rw [cumulant_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg 4, ← h2] at h4
  linarith

/-- Standardized third central moment of `gtsMeasure` equals `gtsSkewness`. -/
theorem centralMoment_three_div_variance_rpow_eq_gtsSkewness
    {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    centralMoment id 3 (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) /
        (variance id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) ^ (3 / 2 : ℝ) =
      gtsSkewness μ βPos βNeg αPos αNeg lamPos lamNeg := by
  rw [centralMoment_three_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg,
    variance_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg, gtsSkewness]

/-- Standardized fourth central moment of `gtsMeasure` equals `gtsKurtosis` when
$\alpha_+ > 0 \lor \alpha_- > 0$. -/
theorem centralMoment_four_div_variance_sq_eq_gtsKurtosis
    {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg) :
    centralMoment id 4 (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) /
        (variance id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) ^ 2 =
      gtsKurtosis μ βPos βNeg αPos αNeg lamPos lamNeg := by
  have hk2 := gtsCumulant_two_pos (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα
  rw [centralMoment_four_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg,
    variance_id_gtsMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg, gtsKurtosis,
    add_div, mul_div_cancel_right₀ _ (sq_pos_of_pos hk2).ne', add_comm]
end CentralMoments

end Papers.arxiv_2205_00586
