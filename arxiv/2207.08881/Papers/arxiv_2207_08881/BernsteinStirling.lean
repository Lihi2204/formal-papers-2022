module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Fermo, Domenico Mezzanotte, Donatella
   Occorsio, "A product integration rule on equispaced nodes for highly oscillating integrals",
   arXiv:2207.08881, https://arxiv.org/abs/2207.08881. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08881.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bernstein Basis Stirling Bounds and Symmetric Gauss--Legendre Exactness (`arXiv:2207.08881v1`)

Analytic and polynomial ingredients for the subinterval $m$-point Gauss--Legendre quadrature error
estimates of Luisa Fermo, Domenico Mezzanotte, and Donatella Occorsio (`arXiv:2207.08881v1`,
Sections 3.1 and 5):

- Pointwise higher-derivative bound
  $\left|\frac{d^r}{dz^r}\kappa(\omega(y - \gamma_{h + 1}^{-1}(z)))\right| \le (\omega a / N)^r$
  (`abs_iteratedDeriv_oscillatoryKernel_subinterval_le`) and binomial-frequency identity
  $\sum_{r = 0}^m \binom{m}{r} m^{m - r} \omega^r = (m + \omega)^m$
  (`binomial_bernstein_frequency_sum`).
- Symmetric-interval Bernstein basis bounds $0 \le \bar{p}_{m, i}(x) \le 1$
  (`intervalBernstein_symm_le_one`), exact interior uniform supremum formula
  $\|\bar{p}_{m, i}\|_{C([-a, a])} = \binom{m}{i}(i / m)^i ((m - i) / m)^{m - i}$ for
  $1 \le i < m$ (`intervalBernstein_symm_max_eq`, `intervalSupNorm_intervalBernstein_symm_eq`),
  and non-asymptotic Stirling upper bound $\bar{p}_{m, i}(x) \le \sqrt{m} / \sqrt{i}$ for
  $1 \le i \le m$ (`intervalBernstein_symm_le_sqrt_div`).
- Christoffel weight normalization $\sum_{j = 0}^{m - 1} \lambda_j = 2$
  (`sum_gaussLegendreSymWeight`) and algebraic degree-$(2m - 1)$ exactness on $[-1, 1]$
  (`integral_eval_eq_sum_gaussLegendreSymWeight`) for the symmetric $m$-point Gauss--Legendre rule.

## Main declarations
- `Papers.arxiv_2207_08881.abs_iteratedDeriv_oscillatoryKernel_subinterval_le`,
  `Papers.arxiv_2207_08881.binomial_bernstein_frequency_sum`.
- `Papers.arxiv_2207_08881.intervalBernstein_symm_le_one`,
  `Papers.arxiv_2207_08881.intervalBernstein_symm_max_eq`,
  `Papers.arxiv_2207_08881.intervalSupNorm_intervalBernstein_symm_eq`,
  `Papers.arxiv_2207_08881.intervalBernstein_symm_le_sqrt_div`.
- `Papers.arxiv_2207_08881.sum_gaussLegendreSymWeight`,
  `Papers.arxiv_2207_08881.integral_eval_eq_sum_gaussLegendreSymWeight`.

## Source correspondence
- `FMO2022_2.tex` (`arXiv:2207.08881v1`):
  Eq. (3.6) (`FMO2022_2.tex:245–248`, `sum_gaussLegendreSymWeight`,
  `integral_eval_eq_sum_gaussLegendreSymWeight`),
  Section 5 proof of Theorem 3.2 (`FMO2022_2.tex:356–367`, `intervalBernstein_symm_le_one`,
  `intervalBernstein_symm_max_eq`, `intervalSupNorm_intervalBernstein_symm_eq`,
  `intervalBernstein_symm_le_sqrt_div`,
  `abs_iteratedDeriv_oscillatoryKernel_subinterval_le`,
  `binomial_bernstein_frequency_sum`).
-/

public section

namespace Papers.arxiv_2207_08881

open Polynomial

/-! ### 1. Kernel Higher-Derivative and Binomial-Frequency Identities -/

private theorem abs_iteratedDeriv_sin_cos_affine_le (α β : ℝ) (r : ℕ) :
    (∀ z : ℝ, |iteratedDeriv r (fun t : ℝ ↦ Real.sin (α * t + β)) z| ≤ |α| ^ r) ∧
      (∀ z : ℝ, |iteratedDeriv r (fun t : ℝ ↦ Real.cos (α * t + β)) z| ≤ |α| ^ r) := by
  have harg : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ α * u + β) α t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul α).add_const β
  have hdsin : deriv (fun t : ℝ ↦ Real.sin (α * t + β)) =
      fun t : ℝ ↦ α * Real.cos (α * t + β) := by
    ext t
    exact (by simpa [mul_comm] using (harg t).sin : HasDerivAt _ _ t).deriv
  have hdcos : deriv (fun t : ℝ ↦ Real.cos (α * t + β)) =
      fun t : ℝ ↦ (-α) * Real.sin (α * t + β) := by
    ext t
    have hd := (harg t).cos
    exact (hd.congr_deriv (by ring)).deriv
  induction r with
  | zero =>
      exact ⟨fun z ↦ by simpa using Real.abs_sin_le_one (α * z + β),
        fun z ↦ by simpa using Real.abs_cos_le_one (α * z + β)⟩
  | succ r ih =>
      refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
      · rw [iteratedDeriv_succ', hdsin, iteratedDeriv_const_mul_field, abs_mul, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih.2 z) (abs_nonneg α)
      · rw [iteratedDeriv_succ', hdcos, iteratedDeriv_const_mul_field, abs_mul, abs_neg,
          pow_succ']
        exact mul_le_mul_of_nonneg_left (ih.1 z) (abs_nonneg α)

/-- Pointwise bound on the $r$-th derivative of the rescaled oscillatory kernel along a partition
subinterval: for $a \ge 0$, $\omega \ge 0$, $y \in \mathbb{R}$, $h, r \in \mathbb{N}$, and
$z \in \mathbb{R}$,
$$\left|\frac{d^r}{dz^r}\Big[\kappa\big(\omega(y - \gamma_{h + 1}^{-1}(z))\big)\Big]\right| \le
\left(\omega \frac{a}{N}\right)^r.$$ -/
theorem abs_iteratedDeriv_oscillatoryKernel_subinterval_le {a ω : ℝ} (ha : 0 ≤ a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) (y : ℝ) (h r : ℕ) (z : ℝ) :
    |iteratedDeriv r (fun t : ℝ ↦ k.eval (ω * (y - unitToSubinterval a ω h t))) z| ≤
      (ω * (a / (subintervalCount a ω : ℝ))) ^ r := by
  let α : ℝ := -(ω * a / (subintervalCount a ω : ℝ))
  let β : ℝ := ω * (y - subintervalNode a ω h - subintervalStep a ω / 2)
  have harg : ∀ t : ℝ, ω * (y - unitToSubinterval a ω h t) = α * t + β := fun t ↦ by
    simp only [α, β, unitToSubinterval_def, subintervalStep_def]
    ring
  have hα_abs : |α| = ω * (a / (subintervalCount a ω : ℝ)) := by
    simp only [α, abs_neg]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hω ha) (Nat.cast_nonneg _)), mul_div_assoc]
  rcases abs_iteratedDeriv_sin_cos_affine_le α β r with ⟨hsin, hcos⟩
  cases k
  · simp only [OscillatoryKernelKind.eval_sin, harg]
    exact hα_abs ▸ hsin z
  · simp only [OscillatoryKernelKind.eval_cos, harg]
    exact hα_abs ▸ hcos z

/-- Binomial identity $\sum_{r = 0}^m \binom{m}{r} m^{m - r} \omega^r = (m + \omega)^m$ for any
degree $m \in \mathbb{N}$ and frequency $\omega \in \mathbb{R}$. -/
theorem binomial_bernstein_frequency_sum (m : ℕ) (ω : ℝ) :
    ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * (m : ℝ) ^ (m - r) * ω ^ r =
      ((m : ℝ) + ω) ^ m := by
  rw [add_comm (m : ℝ) ω, add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-! ### 2. Bernstein Basis Supremum and Non-Asymptotic Stirling Bound -/

/-- Every symmetric-interval Bernstein basis polynomial $\bar{p}_{m, i}$ satisfies
$0 \le \bar{p}_{m, i}(x) \le 1$ on $[-a, a]$ for $a > 0$. -/
theorem intervalBernstein_symm_le_one {a : ℝ} (ha : 0 < a) (m : ℕ) (i : Fin (m + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    0 ≤ Polynomial.intervalBernstein (-a) a m i x ∧
      Polynomial.intervalBernstein (-a) a m i x ≤ 1 := by
  have hab : -a < a := by linarith
  refine ⟨Polynomial.intervalBernstein_nonneg hab m i hx, ?_⟩
  calc Polynomial.intervalBernstein (-a) a m i x
      ≤ ∑ ν ∈ Finset.range (m + 1), Polynomial.intervalBernstein (-a) a m ν x :=
        Finset.single_le_sum (fun ν _ ↦ Polynomial.intervalBernstein_nonneg hab m ν hx)
          (Finset.mem_range.mpr i.2)
    _ = 1 := Polynomial.sum_intervalBernstein (-a) a m x

/-- Pointwise upper bound on the interior symmetric-interval Bernstein basis polynomial
$\bar{p}_{m, i}(x)$ ($1 \le i < m$) over $[-a, a]$ ($a > 0$):
$$\bar{p}_{m, i}(x) \le \binom{m}{i}\left(\frac{i}{m}\right)^i
\left(\frac{m - i}{m}\right)^{m - i}.$$ -/
theorem intervalBernstein_symm_max_eq {a : ℝ} (ha : 0 < a) {m i : ℕ} (hi1 : 1 ≤ i)
    (him : i < m) :
    ∀ x ∈ Set.Icc (-a) a,
      Polynomial.intervalBernstein (-a) a m i x ≤
        (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (((m - i : ℕ) : ℝ) / m) ^ (m - i) := by
  intro x hx
  have hab : -a < a := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hmi_pos : (0 : ℝ) < (m - i : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt him)
  let u : ℝ := (x + a) / (2 * a)
  have hu0 : 0 ≤ u := div_nonneg (by linarith [hx.1]) (by positivity)
  have hu1 : 0 ≤ 1 - u := by
    have : 1 - u = (a - x) / (2 * a) := by simp only [u]; field_simp [ha.ne']; ring
    rw [this]
    exact div_nonneg (by linarith [hx.2]) (by positivity)
  let w₁ : ℝ := (i : ℝ) / m
  let w₂ : ℝ := ((m - i : ℕ) : ℝ) / m
  have hw₁ : 0 < w₁ := div_pos hi_pos hm_pos
  have hw₂ : 0 < w₂ := div_pos hmi_pos hm_pos
  have hw_sum : w₁ + w₂ = 1 := by
    simp only [w₁, w₂, ← add_div]
    rw [← Nat.cast_add, Nat.add_sub_of_le him.le, div_self hm_pos.ne']
  let p₁ : ℝ := u / w₁
  let p₂ : ℝ := (1 - u) / w₂
  have hp₁ : 0 ≤ p₁ := div_nonneg hu0 hw₁.le
  have hp₂ : 0 ≤ p₂ := div_nonneg hu1 hw₂.le
  have hamgm : p₁ ^ w₁ * p₂ ^ w₂ ≤ 1 := by
    calc p₁ ^ w₁ * p₂ ^ w₂
        ≤ w₁ * p₁ + w₂ * p₂ :=
          Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁ hp₂ hw_sum
      _ = u + (1 - u) := by
          simp only [p₁, p₂, mul_div_cancel₀ _ hw₁.ne', mul_div_cancel₀ _ hw₂.ne']
      _ = 1 := by ring
  have hpow : (p₁ ^ w₁ * p₂ ^ w₂) ^ m ≤ 1 :=
    pow_le_one₀ (mul_nonneg (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _)) hamgm
  have hp₁_pow : (p₁ ^ w₁) ^ m = p₁ ^ i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp₁]
    have hexp : w₁ * (m : ℝ) = (i : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
    rw [hexp, Real.rpow_natCast]
  have hp₂_pow : (p₂ ^ w₂) ^ m = p₂ ^ (m - i) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp₂]
    have hexp : w₂ * (m : ℝ) = ((m - i : ℕ) : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hp₁_pow, hp₂_pow] at hpow
  have hu_le : u ^ i * (1 - u) ^ (m - i) ≤ w₁ ^ i * w₂ ^ (m - i) := by
    have hpos : 0 < w₁ ^ i * w₂ ^ (m - i) := mul_pos (pow_pos hw₁ _) (pow_pos hw₂ _)
    have hrew : (p₁ ^ i * p₂ ^ (m - i)) * (w₁ ^ i * w₂ ^ (m - i)) =
        u ^ i * (1 - u) ^ (m - i) := by
      simp only [p₁, p₂, div_pow]
      field_simp [hw₁.ne', hw₂.ne']
    nlinarith [mul_le_mul_of_nonneg_right hpow hpos.le]
  have hbern : Polynomial.intervalBernstein (-a) a m i x =
      (m.choose i : ℝ) * (u ^ i * (1 - u) ^ (m - i)) := by
    rw [Polynomial.intervalBernstein_apply hab m i x]
    have h1u : 1 - u = (a - x) / (2 * a) := by simp only [u]; field_simp [ha.ne']; ring
    have h2a : a - -a = 2 * a := by ring
    have hpow2a : (2 * a) ^ i * (2 * a) ^ (m - i) = (2 * a) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le him.le]
    rw [sub_neg_eq_add, h2a, h1u]
    simp only [u, div_pow]
    calc (m.choose i : ℝ) * (x + a) ^ i * (a - x) ^ (m - i) / (2 * a) ^ m
        = (m.choose i : ℝ) * ((x + a) ^ i * (a - x) ^ (m - i) /
            ((2 * a) ^ i * (2 * a) ^ (m - i))) := by rw [hpow2a]; ring
      _ = (m.choose i : ℝ) * ((x + a) ^ i / (2 * a) ^ i *
            ((a - x) ^ (m - i) / (2 * a) ^ (m - i))) := by ring
  rw [hbern, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg _)

/-- Exact uniform supremum norm of the interior symmetric-interval Bernstein basis polynomial
$\bar{p}_{m, i}$ ($1 \le i < m$) on $[-a, a]$ ($a > 0$):
$$\|\bar{p}_{m, i}\|_{C([-a, a])} = \binom{m}{i}\left(\frac{i}{m}\right)^i
\left(\frac{m - i}{m}\right)^{m - i}.$$ -/
theorem intervalSupNorm_intervalBernstein_symm_eq {a : ℝ} (ha : 0 < a) {m i : ℕ} (hi1 : 1 ≤ i)
    (him : i < m) :
    Approximation.intervalSupNorm (-a) a (Polynomial.intervalBernstein (-a) a m i) =
      (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (((m - i : ℕ) : ℝ) / m) ^ (m - i) := by
  have hab : -a < a := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_nonneg : 0 ≤ (m.choose i : ℝ) * ((i : ℝ) / m) ^ i *
      (((m - i : ℕ) : ℝ) / m) ^ (m - i) := by positivity
  refine le_antisymm ?_ ?_
  · refine Approximation.intervalSupNorm_le hM_nonneg fun x hx ↦ ?_
    rw [abs_of_nonneg (Polynomial.intervalBernstein_nonneg hab m i hx)]
    exact intervalBernstein_symm_max_eq ha hi1 him x hx
  · let x₀ : ℝ := -a + 2 * a * ((i : ℝ) / m)
    have hi_le : (i : ℝ) ≤ m := Nat.cast_le.mpr him.le
    have hfrac0 : 0 ≤ (i : ℝ) / m := by positivity
    have hfrac1 : (i : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hi_le
    have hx₀_mem : x₀ ∈ Set.Icc (-a) a :=
      ⟨by simp only [x₀]; nlinarith, by simp only [x₀]; nlinarith⟩
    have hle := Approximation.abs_le_intervalSupNorm
      (Polynomial.continuous_intervalBernstein (-a) a m i).continuousOn hx₀_mem
    rw [abs_of_nonneg (Polynomial.intervalBernstein_nonneg hab m i hx₀_mem)] at hle
    have heval : Polynomial.intervalBernstein (-a) a m i x₀ =
        (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (((m - i : ℕ) : ℝ) / m) ^ (m - i) := by
      rw [Polynomial.intervalBernstein_apply hab m i x₀]
      have hx_add : x₀ - -a = 2 * a * ((i : ℝ) / m) := by simp only [x₀]; ring
      have hx_sub : a - x₀ = 2 * a * (((m - i : ℕ) : ℝ) / m) := by
        simp only [x₀, Nat.cast_sub him.le]
        field_simp [hm_pos.ne']
        ring
      have h2a : a - -a = 2 * a := by ring
      have hpow2a : (2 * a) ^ i * (2 * a) ^ (m - i) = (2 * a) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le him.le]
      rw [hx_add, hx_sub, h2a, ← hpow2a]
      calc (m.choose i : ℝ) * (2 * a * ((i : ℝ) / m)) ^ i *
            (2 * a * (((m - i : ℕ) : ℝ) / m)) ^ (m - i) /
            ((2 * a) ^ i * (2 * a) ^ (m - i))
          = (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (((m - i : ℕ) : ℝ) / m) ^ (m - i) *
              (((2 * a) ^ i * (2 * a) ^ (m - i)) / ((2 * a) ^ i * (2 * a) ^ (m - i))) := by
            simp only [mul_pow]; ring
        _ = (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (((m - i : ℕ) : ℝ) / m) ^ (m - i) := by
            rw [div_self (by positivity), mul_one]
    linarith

private theorem factorial_le_exp_one_mul_stirling {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hseq_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact Stirling.stirlingSeq'_pos k
  have hseq_le : Stirling.stirlingSeq m ≤ Real.exp 1 / Real.sqrt 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (Stirling.stirlingSeq'_antitone (Nat.zero_le k)).trans_eq Stirling.stirlingSeq_one
  have hlog_le : Real.log (Stirling.stirlingSeq m) ≤ Real.log (Real.exp 1 / Real.sqrt 2) :=
    Real.log_le_log hseq_pos hseq_le
  rw [Stirling.log_stirlingSeq_formula m] at hlog_le
  have hfact_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have hrhs_pos : 0 < Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  rw [← Real.log_le_log_iff hfact_pos hrhs_pos]
  have hlog_rhs : Real.log (Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m) =
      Real.log (Real.exp 1 / Real.sqrt 2) + 1 / 2 * Real.log (2 * (m : ℝ)) +
        (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_exp,
      Real.log_sqrt hm_pos.le, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.log_mul two_ne_zero hm_pos.ne', Real.log_pow]
    ring
  linarith

/-- Non-asymptotic Stirling upper bound on the symmetric-interval Bernstein basis polynomials:
for $a > 0$, $m \ge 1$, $1 \le i \le m$, and $x \in [-a, a]$,
$$\bar{p}_{m, i}(x) \le \frac{\sqrt{m}}{\sqrt{i}}.$$ -/
theorem intervalBernstein_symm_le_sqrt_div {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (m + 1)) (hi : 1 ≤ i.1) {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    Polynomial.intervalBernstein (-a) a m i x ≤ Real.sqrt m / Real.sqrt i.1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hi_pos : (0 : ℝ) < i.1 := Nat.cast_pos.mpr hi
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with him_eq | him_lt
  · have hle1 := (intervalBernstein_symm_le_one ha m i hx).2
    have hdiv1 : Real.sqrt m / Real.sqrt i.1 = 1 := by
      rw [him_eq, div_self (Real.sqrt_pos.mpr hm_pos).ne']
    exact hle1.trans_eq hdiv1.symm
  · let j : ℕ := m - i.1
    have hj1 : 1 ≤ j := Nat.sub_pos_of_lt him_lt
    have hij : i.1 + j = m := Nat.add_sub_of_le him_lt.le
    have hmax := intervalBernstein_symm_max_eq ha hi him_lt x hx
    refine hmax.trans ?_
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hi_pos)]
    have hst_m := factorial_le_exp_one_mul_stirling hm
    have hst_i := Stirling.le_factorial_stirling i.1
    have hst_j := Stirling.le_factorial_stirling j
    have hchoose : (m.choose i.1 : ℝ) * (i.1.factorial : ℝ) * (j.factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial him_lt.le
    have hpi_e : Real.exp 1 ≤ 2 * Real.pi * Real.sqrt j := by
      have hsqrt_j : (1 : ℝ) ≤ Real.sqrt j :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ^ 2 ≤ j by omega))
      have he3 := Real.exp_one_lt_d9
      have hpi3 := Real.pi_gt_three
      nlinarith
    have hsqrt_prod : Real.sqrt (2 * Real.pi * i.1) * Real.sqrt (2 * Real.pi * j) =
        2 * Real.pi * Real.sqrt i.1 * Real.sqrt j := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (i.1 : ℝ),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (j : ℝ)]
      calc (Real.sqrt (2 * Real.pi) * Real.sqrt i.1) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt j)
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              Real.sqrt i.1 * Real.sqrt j := by ring
        _ = 2 * Real.pi * Real.sqrt i.1 * Real.sqrt j := by
              rw [Real.mul_self_sqrt (by positivity)]
    have hden_pos : 0 < (i.1.factorial : ℝ) * (j.factorial : ℝ) * (m : ℝ) ^ m := by
      positivity
    refine le_of_mul_le_mul_right ?_ hden_pos
    have hi_pow : ((i.1 : ℝ) / m) ^ i.1 * (m : ℝ) ^ i.1 = (i.1 : ℝ) ^ i.1 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hm_pos.ne')]
    have hj_pow : ((j : ℝ) / m) ^ j * (m : ℝ) ^ j = (j : ℝ) ^ j := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hm_pos.ne')]
    have hlhs : ((m.choose i.1 : ℝ) * ((i.1 : ℝ) / m) ^ i.1 * ((j : ℝ) / m) ^ j *
          Real.sqrt i.1) * ((i.1.factorial : ℝ) * (j.factorial : ℝ) * (m : ℝ) ^ m) =
        (m.factorial : ℝ) * ((i.1 : ℝ) ^ i.1 * (j : ℝ) ^ j * Real.sqrt i.1) := by
      have hm_pow : (m : ℝ) ^ m = (m : ℝ) ^ i.1 * (m : ℝ) ^ j := by rw [← pow_add, hij]
      rw [hm_pow]
      calc ((m.choose i.1 : ℝ) * ((i.1 : ℝ) / m) ^ i.1 * ((j : ℝ) / m) ^ j * Real.sqrt i.1) *
            ((i.1.factorial : ℝ) * (j.factorial : ℝ) * ((m : ℝ) ^ i.1 * (m : ℝ) ^ j))
          = ((m.choose i.1 : ℝ) * (i.1.factorial : ℝ) * (j.factorial : ℝ)) *
              ((((i.1 : ℝ) / m) ^ i.1 * (m : ℝ) ^ i.1) *
                (((j : ℝ) / m) ^ j * (m : ℝ) ^ j) * Real.sqrt i.1) := by ring
        _ = (m.factorial : ℝ) * ((i.1 : ℝ) ^ i.1 * (j : ℝ) ^ j * Real.sqrt i.1) := by
              rw [hchoose, hi_pow, hj_pow]
    rw [hlhs]
    have hst_ij : 2 * Real.pi * Real.sqrt i.1 * Real.sqrt j *
        (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j) ≤
        (i.1.factorial : ℝ) * (j.factorial : ℝ) := by
      calc 2 * Real.pi * Real.sqrt i.1 * Real.sqrt j *
            (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j)
          = (Real.sqrt (2 * Real.pi * i.1) * ((i.1 : ℝ) / Real.exp 1) ^ i.1) *
              (Real.sqrt (2 * Real.pi * j) * ((j : ℝ) / Real.exp 1) ^ j) := by
            rw [← hsqrt_prod]; ring
        _ ≤ (i.1.factorial : ℝ) * (j.factorial : ℝ) :=
            mul_le_mul hst_i hst_j (by positivity) (by positivity)
    have hexp_pow : (Real.exp 1) ^ i.1 * (Real.exp 1) ^ j = (Real.exp 1) ^ m := by
      rw [← pow_add, hij]
    have hstep1 : (m.factorial : ℝ) * ((i.1 : ℝ) ^ i.1 * (j : ℝ) ^ j * Real.sqrt i.1) ≤
        Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m *
          ((i.1 : ℝ) ^ i.1 * (j : ℝ) ^ j * Real.sqrt i.1) :=
      mul_le_mul_of_nonneg_right hst_m (by positivity)
    refine hstep1.trans ?_
    have hstep2 : Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m *
          ((i.1 : ℝ) ^ i.1 * (j : ℝ) ^ j * Real.sqrt i.1) =
        Real.exp 1 * Real.sqrt m * (m : ℝ) ^ m * Real.sqrt i.1 *
          (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j) := by
      have hdiv_i : (i.1 : ℝ) ^ i.1 = ((i.1 : ℝ) / Real.exp 1) ^ i.1 * (Real.exp 1) ^ i.1 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_pos 1).ne')]
      have hdiv_j : (j : ℝ) ^ j = ((j : ℝ) / Real.exp 1) ^ j * (Real.exp 1) ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_pos 1).ne')]
      have hdiv_m : ((m : ℝ) / Real.exp 1) ^ m * (Real.exp 1) ^ m = (m : ℝ) ^ m := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_pos 1).ne')]
      calc Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m *
            ((i.1 : ℝ) ^ i.1 * (j : ℝ) ^ j * Real.sqrt i.1)
          = Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m *
              ((((i.1 : ℝ) / Real.exp 1) ^ i.1 * (Real.exp 1) ^ i.1) *
                (((j : ℝ) / Real.exp 1) ^ j * (Real.exp 1) ^ j) * Real.sqrt i.1) := by
              rw [← hdiv_i, ← hdiv_j]
        _ = Real.exp 1 * Real.sqrt m * (((m : ℝ) / Real.exp 1) ^ m *
              ((Real.exp 1) ^ i.1 * (Real.exp 1) ^ j)) * Real.sqrt i.1 *
              (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j) := by ring
        _ = Real.exp 1 * Real.sqrt m * (m : ℝ) ^ m * Real.sqrt i.1 *
              (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j) := by
              rw [hexp_pow, hdiv_m]
    rw [hstep2]
    calc Real.exp 1 * Real.sqrt m * (m : ℝ) ^ m * Real.sqrt i.1 *
          (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j)
        ≤ (2 * Real.pi * Real.sqrt j) * Real.sqrt m * (m : ℝ) ^ m * Real.sqrt i.1 *
            (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j) := by
          gcongr
      _ = Real.sqrt m * (2 * Real.pi * Real.sqrt i.1 * Real.sqrt j *
            (((i.1 : ℝ) / Real.exp 1) ^ i.1 * ((j : ℝ) / Real.exp 1) ^ j)) * (m : ℝ) ^ m := by
          ring
      _ ≤ Real.sqrt m * ((i.1.factorial : ℝ) * (j.factorial : ℝ)) * (m : ℝ) ^ m := by
          gcongr
      _ = Real.sqrt m * ((i.1.factorial : ℝ) * (j.factorial : ℝ) * (m : ℝ) ^ m) := by
          ring

/-! ### 3. Symmetric $m$-Point Gauss--Legendre Exactness on $[-1, 1]$ -/

/-- The Christoffel weights of the $m$-point Gauss--Legendre quadrature rule on $[-1, 1]$ sum to
$2$ for every $m \ge 1$. -/
theorem sum_gaussLegendreSymWeight {m : ℕ} (hm : 1 ≤ m) :
    ∑ j : Fin m, gaussLegendreSymWeight m j = 2 := by
  let e : Fin m ≃ Fin (m - 1 + 1) := finCongr (by omega)
  have hsum := (Quadrature.isExactOfDegree_gaussLegendreUnitRule (m - 1)).sum_weights
  calc ∑ j : Fin m, gaussLegendreSymWeight m j
      = ∑ j : Fin m, 2 * (Quadrature.gaussLegendreUnitRule (m - 1)).weights (e j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [gaussLegendreSymWeight_def]
        rfl
    _ = 2 * ∑ j : Fin (m - 1 + 1), (Quadrature.gaussLegendreUnitRule (m - 1)).weights j := by
        rw [← Finset.mul_sum, Fintype.sum_equiv e _ _ fun _ ↦ rfl]
    _ = 2 := by rw [hsum, mul_one]

/-- The symmetric $m$-point Gauss--Legendre quadrature rule on $[-1, 1]$ integrates every real
polynomial $Q$ of degree at most $2m - 1$ ($m \ge 1$) without error:
$$\int_{-1}^1 Q(z)\,dz = \sum_{j = 0}^{m - 1} \lambda_j\,Q(z_j).$$ -/
theorem integral_eval_eq_sum_gaussLegendreSymWeight {m : ℕ} (hm : 1 ≤ m) {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ 2 * m - 1) :
    ∫ z in (-1 : ℝ)..1, Q.eval z =
      ∑ j : Fin m, gaussLegendreSymWeight m j * Q.eval (gaussLegendreSymNode m j) := by
  let e : Fin m ≃ Fin (m - 1 + 1) := finCongr (by omega)
  have hdeg : Q.natDegree ≤ 2 * (m - 1) + 1 := by omega
  have hexact :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule (m - 1)).evalInterval_poly (-1) 2 hdeg
  have h1 : (-1 : ℝ) + 2 = 1 := by norm_num
  rw [h1] at hexact
  rw [← hexact, Quadrature.UnitRule.evalInterval_apply]
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gaussLegendreSymWeight_def, gaussLegendreSymNode_def]
  have hnode : (-1 : ℝ) + 2 * (Quadrature.gaussLegendreUnitRule (m - 1)).nodes (e j) =
      2 * (Quadrature.gaussLegendreUnitRule (m - 1)).nodes ⟨j.1, by omega⟩ - 1 := by
    change (-1 : ℝ) + 2 * (Quadrature.gaussLegendreUnitRule (m - 1)).nodes ⟨j.1, _⟩ = _
    ring
  rw [hnode]
  change 2 * ((Quadrature.gaussLegendreUnitRule (m - 1)).weights ⟨j.1, _⟩ * _) = _
  ring

end Papers.arxiv_2207_08881
