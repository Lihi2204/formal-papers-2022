module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On fractional sums of the
   divisor functions", arXiv:2207.00923, https://arxiv.org/abs/2207.00923, DOI:
   https://doi.org/10.1142/S1793042123500665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2207_00923/README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.WeylInequality
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional Sums of Arithmetic Functions and the $k$-Fold Divisor Function

This module defines the fractional sum $S_f(x) = \sum_{n \le x} f(\lfloor x/n \rfloor)$, the
asymptotic series constant $C_f = \sum_{n=1}^\infty f(n)/(n(n+1))$, and the generalized $k$-fold
divisor function $\tau_k(n) = (\zeta^k)(n)$ from Wei Zhang, *On fractional sums of the divisor
functions*, `arXiv:2207.00923v2` (*International Journal of Number Theory*, 2023), together with
their convergence, tail-decay, tuple-representation, subpolynomial growth, and $k = 0, 1$ base
case properties.

## Main declarations

- `Papers.arxiv_2207_00923.fractionalSum`, `Papers.arxiv_2207_00923.fractionalConst`,
  `Papers.arxiv_2207_00923.summable_div_mul_succ_of_le_rpow`,
  `Papers.arxiv_2207_00923.norm_tsum_Ici_div_mul_succ_le`: fractional sum $S_f(x)$, asymptotic
  constant $C_f$, absolute convergence, and explicit tail decay.
- `Papers.arxiv_2207_00923.divisorCount`,
  `Papers.arxiv_2207_00923.divisorCount_eq_card_prod_tuples`,
  `Papers.arxiv_2207_00923.divisorCount_eq_card_prodTupleFiber`,
  `Papers.arxiv_2207_00923.exists_divisorCount_le_mul_rpow`,
  `Papers.arxiv_2207_00923.exists_sum_Icc_divisorCount_le`,
  `Papers.arxiv_2207_00923.fractionalConst_divisorCount_pos`,
  `Papers.arxiv_2207_00923.abs_fractionalSum_divisorCount_zero_sub_le`,
  `Papers.arxiv_2207_00923.abs_fractionalSum_divisorCount_one_sub_le`: generalized $k$-fold
  divisor function $\tau_k(n)$, tuple fiber identity, subpolynomial bounds, and base cases
  $k = 0, 1$.

## Source correspondence

`main.tex` (`arXiv:2207.00923v2`):
- Section 1 (lines 70--91): `fractionalSum`, `fractionalConst`,
  `summable_div_mul_succ_of_le_rpow`, `norm_tsum_Ici_div_mul_succ_le`.
- Section 1 & Section 2 (lines 126, 166, 266--279, 312): `divisorCount`,
  `divisorCount_eq_card_prod_tuples`, `divisorCount_eq_card_prodTupleFiber`,
  `exists_divisorCount_le_mul_rpow`, `exists_sum_Icc_divisorCount_le`,
  `summable_divisorCount_div_mul_succ`, `fractionalConst_divisorCount_pos`,
  `abs_fractionalSum_divisorCount_zero_sub_le`, `abs_fractionalSum_divisorCount_one_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00923

/-! ### 1. Fractional Sum $S_f(x)$, Constant $C_f$, and Series Convergence -/

section FractionalSumBasic

/-- The fractional sum $S_f(x) = \sum_{1 \le n \le x} f(\lfloor x / n \rfloor)$ of an arithmetic
sequence $f : \mathbb{N} \to R$ up to $x \in \mathbb{R}$. -/
noncomputable def fractionalSum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (x : ℝ) : R :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊

/-- Definitional unfolding of `fractionalSum`. -/
theorem fractionalSum_def {R : Type*} [AddCommMonoid R] (f : ℕ → R) (x : ℝ) :
    fractionalSum f x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ := by rfl

/-- For $x < 1$, the summation range $[1, \lfloor x \rfloor_+]$ is empty and $S_f(x) = 0$. -/
@[simp, grind =]
theorem fractionalSum_of_lt_one {R : Type*} [AddCommMonoid R] (f : ℕ → R) {x : ℝ} (hx : x < 1) :
    fractionalSum f x = 0 := by
  rw [fractionalSum_def, Nat.floor_eq_zero.mpr hx]; simp

/-- At $x = 1$, the fractional sum evaluates to $S_f(1) = f(1)$. -/
@[simp, grind =]
theorem fractionalSum_one {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    fractionalSum f 1 = f 1 := by simp [fractionalSum_def]

/-- Pointwise additivity $S_{f + g}(x) = S_f(x) + S_g(x)$ of `fractionalSum`. -/
theorem fractionalSum_add {R : Type*} [AddCommMonoid R] (f g : ℕ → R) (x : ℝ) :
    fractionalSum (fun n ↦ f n + g n) x = fractionalSum f x + fractionalSum g x := by
  rw [fractionalSum_def, fractionalSum_def, fractionalSum_def, Finset.sum_add_distrib]

/-- Scalar linearity $S_{c \cdot f}(x) = c \cdot S_f(x)$ of `fractionalSum`. -/
theorem fractionalSum_const_mul {R : Type*} [Semiring R] (c : R) (f : ℕ → R) (x : ℝ) :
    fractionalSum (fun n ↦ c * f n) x = c * fractionalSum f x := by
  rw [fractionalSum_def, fractionalSum_def, Finset.mul_sum]

/-- Compatibility of `fractionalSum` with additive monoid homomorphisms. -/
theorem map_fractionalSum {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (φ : F) (f : ℕ → R) (x : ℝ) :
    φ (fractionalSum f x) = fractionalSum (fun n ↦ φ (f n)) x := by
  rw [fractionalSum_def, fractionalSum_def, map_sum]

/-- The asymptotic density constant $C_f = \sum_{n=1}^\infty \frac{f(n)}{n(n + 1)}$, indexed over
$n \in \mathbb{N}$ via $n \mapsto n + 1$. -/
noncomputable def fractionalConst {𝕜 : Type*} [Semifield 𝕜] [TopologicalSpace 𝕜] (f : ℕ → 𝕜) : 𝕜 :=
  ∑' n : ℕ, f (n + 1) / (((n + 1 : ℕ) : 𝕜) * ((n + 2 : ℕ) : 𝕜))

/-- Definitional unfolding of `fractionalConst`. -/
theorem fractionalConst_def {𝕜 : Type*} [Semifield 𝕜] [TopologicalSpace 𝕜] (f : ℕ → 𝕜) :
    fractionalConst f = ∑' n : ℕ, f (n + 1) / (((n + 1 : ℕ) : 𝕜) * ((n + 2 : ℕ) : 𝕜)) := by rfl

/-- Representation of `fractionalConst` as an infinite series over
$\mathbb{N}_+$. -/
theorem fractionalConst_eq_tsum_pnat {𝕜 : Type*} [Semifield 𝕜] [TopologicalSpace 𝕜] (f : ℕ → 𝕜) :
    fractionalConst f = ∑' n : ℕ+, f (n : ℕ) / (((n : ℕ) : 𝕜) * (((n : ℕ) + 1 : ℕ) : 𝕜)) := by
  rw [fractionalConst_def, ← tsum_pnat_eq_tsum_succ
    (f := fun m : ℕ ↦ f m / ((m : 𝕜) * ((m + 1 : ℕ) : 𝕜)))]

end FractionalSumBasic

section FractionalConstAnalytic

private lemma rpow_div_mul_succ_le_sub {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ η / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
      (2 / (1 - η)) * ((m : ℝ) ^ (η - 1) - ((m + 1 : ℕ) : ℝ) ^ (η - 1)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hderiv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun u : ℝ ↦ -u ^ (η - 1)) ((1 - η) * t ^ (η - 2)) t := fun t ht ↦ by
    have ht_pos : 0 < t := hm_pos.trans ht.1
    exact ((Real.hasDerivAt_rpow_const (p := η - 1) (Or.inl ht_pos.ne')).neg).congr_deriv
      (by rw [show (η - 1) - 1 = η - 2 by ring]; ring)
  have hcont : ContinuousOn (fun u : ℝ ↦ -u ^ (η - 1)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    ContinuousOn.neg fun t ht ↦
      (Real.continuousAt_rpow_const t (η - 1)
        (Or.inl (hm_pos.trans_le ht.1).ne')).continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ -u ^ (η - 1))
    (fun t ↦ (1 - η) * t ^ (η - 2)) hlt hcont hderiv
  have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hsub1, div_one] at hc_eq
  have hc_pos : 0 < c := hm_pos.trans hc_mem.1
  have hpow_ge : ((m + 1 : ℕ) : ℝ) ^ (η - 2) ≤ c ^ (η - 2) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
  have hsq_le : ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 2 * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    nlinarith [hm1_pos]
  have hrpow_sub : ((m + 1 : ℕ) : ℝ) ^ η / ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) =
      ((m + 1 : ℕ) : ℝ) ^ (η - 2) := by
    rw [show ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) = ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_sub hm1_pos]
  have hstep1 : (m : ℝ) ^ η / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
      2 * ((m + 1 : ℕ) : ℝ) ^ (η - 2) := by
    calc (m : ℝ) ^ η / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
        ≤ ((m + 1 : ℕ) : ℝ) ^ η / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hm_pos.le hlt.le hη0) (by positivity)
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ η / (((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * (((m + 1 : ℕ) : ℝ) ^ η / ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by ring
      _ = 2 * ((m + 1 : ℕ) : ℝ) ^ (η - 2) := by rw [hrpow_sub]
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
  calc (m : ℝ) ^ η / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
      ≤ 2 * c ^ (η - 2) := hstep1.trans (mul_le_mul_of_nonneg_left hpow_ge zero_le_two)
    _ = (2 / (1 - η)) * ((1 - η) * c ^ (η - 2)) := by field_simp [h1η_pos.ne']
    _ = (2 / (1 - η)) * ((m : ℝ) ^ (η - 1) - ((m + 1 : ℕ) : ℝ) ^ (η - 1)) := by
        rw [hc_eq]; ring

/-- Absolute convergence of $\sum_{n=0}^\infty \frac{f(n+1)}{(n+1)(n+2)}$ over $\mathbb{R}$ or
$\mathbb{C}$ whenever $\|f(n)\| \le C n^\eta$ for all $n \ge 1$ with $\eta < 1$. -/
theorem summable_div_mul_succ_of_le_rpow {𝕜 : Type*} [RCLike 𝕜] {f : ℕ → 𝕜} {C η : ℝ}
    (hη : η < 1) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ η) :
    Summable (fun n : ℕ ↦ f (n + 1) / (((n + 1 : ℕ) : 𝕜) * ((n + 2 : ℕ) : 𝕜))) := by
  have hC_nn : 0 ≤ C := by
    have h1 := hf 1 le_rfl
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hp : Summable (fun m : ℕ ↦ (m : ℝ) ^ (η - 2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp_shift : Summable (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (η - 2)) :=
    ((summable_nat_add_iff 1).mpr hp).mul_left C
  refine Summable.of_norm_bounded hp_shift fun n ↦ ?_
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [norm_div, norm_mul, RCLike.norm_natCast, RCLike.norm_natCast]
  calc ‖f (n + 1)‖ / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ η) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (hf (n + 1) (Nat.succ_pos n)) (by positivity)
    _ ≤ (C * ((n + 1 : ℕ) : ℝ) ^ η) / (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
        refine div_le_div_of_nonneg_left (mul_nonneg hC_nn (by positivity)) (by positivity) ?_
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
        nlinarith
    _ = C * (((n + 1 : ℕ) : ℝ) ^ η / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by norm_num; ring
    _ = C * ((n + 1 : ℕ) : ℝ) ^ (η - 2) := by rw [← Real.rpow_sub hn1_pos]

/-- Explicit power-tail bound for the fractional-sum series: if $0 \le \eta < 1$, $C \ge 0$, and
$\|f(n)\| \le C n^\eta$ for all $n \ge 1$, then for every $D_0 \ge 1$,
$$\sum_{m = 0}^\infty \frac{\|f(D_0 + m)\|}{(D_0 + m)(D_0 + m + 1)} \le
  \frac{2 C}{1 - \eta} D_0^{\eta - 1}.$$ -/
theorem norm_tsum_Ici_div_mul_succ_le {𝕜 : Type*} [RCLike 𝕜] {f : ℕ → 𝕜} {C η : ℝ}
    (hC : 0 ≤ C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ η) {D₀ : ℕ} (hD₀ : 1 ≤ D₀) :
    (∑' m : ℕ, ‖f (D₀ + m) / (((D₀ + m : ℕ) : 𝕜) * ((D₀ + m + 1 : ℕ) : 𝕜))‖) ≤
      (2 * C / (1 - η)) * (D₀ : ℝ) ^ (η - 1) := by
  have hsum_base : Summable (fun n : ℕ ↦ ‖f (n + 1) / (((n + 1 : ℕ) : 𝕜) * ((n + 2 : ℕ) : 𝕜))‖) :=
    (summable_div_mul_succ_of_le_rpow hη1 hf).norm
  have hsum : Summable (fun m : ℕ ↦
      ‖f (D₀ + m) / (((D₀ + m : ℕ) : 𝕜) * ((D₀ + m + 1 : ℕ) : 𝕜))‖) := by
    have hshift := (summable_nat_add_iff (D₀ - 1)).mpr hsum_base
    refine hshift.congr fun m ↦ ?_
    rw [show m + (D₀ - 1) + 1 = D₀ + m by omega, show m + (D₀ - 1) + 2 = D₀ + m + 1 by omega]
  refine hsum.tsum_le_of_sum_range_le fun K ↦ ?_
  calc ∑ m ∈ Finset.range K, ‖f (D₀ + m) / (((D₀ + m : ℕ) : 𝕜) * ((D₀ + m + 1 : ℕ) : 𝕜))‖
      ≤ ∑ m ∈ Finset.range K,
          (2 * C / (1 - η)) *
            (((D₀ + m : ℕ) : ℝ) ^ (η - 1) - ((D₀ + (m + 1) : ℕ) : ℝ) ^ (η - 1)) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hm1 : 1 ≤ D₀ + m := by omega
        rw [norm_div, norm_mul, RCLike.norm_natCast, RCLike.norm_natCast]
        calc ‖f (D₀ + m)‖ / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))
            ≤ (C * ((D₀ + m : ℕ) : ℝ) ^ η) /
                (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (hf (D₀ + m) hm1) (by positivity)
          _ = C * (((D₀ + m : ℕ) : ℝ) ^ η /
                (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) := by ring
          _ ≤ C * ((2 / (1 - η)) *
                (((D₀ + m : ℕ) : ℝ) ^ (η - 1) - ((D₀ + m + 1 : ℕ) : ℝ) ^ (η - 1))) :=
              mul_le_mul_of_nonneg_left (rpow_div_mul_succ_le_sub hη0 hη1 hm1) hC
          _ = (2 * C / (1 - η)) *
                (((D₀ + m : ℕ) : ℝ) ^ (η - 1) - ((D₀ + (m + 1) : ℕ) : ℝ) ^ (η - 1)) := by
              rw [show D₀ + (m + 1) = D₀ + m + 1 by omega]; ring
    _ = (2 * C / (1 - η)) *
          (((D₀ : ℝ) ^ (η - 1) - ((D₀ + K : ℕ) : ℝ) ^ (η - 1))) := by
        rw [← Finset.mul_sum,
          Finset.sum_range_sub' (fun m ↦ ((D₀ + m : ℕ) : ℝ) ^ (η - 1)) K]
        simp
    _ ≤ (2 * C / (1 - η)) * (D₀ : ℝ) ^ (η - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) (sub_nonneg.mpr hη1.le))
        have hpos : 0 ≤ ((D₀ + K : ℕ) : ℝ) ^ (η - 1) := by positivity
        linarith


end FractionalConstAnalytic

/-! ### 3. The Generalized $k$-Fold Divisor Function $\tau_k(n)$ -/

section DivisorCount

/-- The generalized $k$-fold divisor function $\tau_k(n) = (\zeta^k)(n)$, defined via the $k$-th
Dirichlet convolution power of `ArithmeticFunction.zeta`. -/
def divisorCount (k n : ℕ) : ℕ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n

/-- Definitional unfolding of `divisorCount`. -/
theorem divisorCount_def (k n : ℕ) :
    divisorCount k n = ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n := by rfl

/-- At $n = 0$, $\tau_k(0) = 0$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem divisorCount_zero_right (k : ℕ) : divisorCount k 0 = 0 := by
  rw [divisorCount_def]; exact ArithmeticFunction.map_zero

/-- At $n = 1$, $\tau_k(1) = 1$ for every $k \in \mathbb{N}$ (including $k = 0$). -/
@[simp, grind =]
theorem divisorCount_one_right (k : ℕ) : divisorCount k 1 = 1 := by
  rw [divisorCount_def]
  induction k with
  | zero => simp
  | succ k ih => rw [_root_.pow_succ, ArithmeticFunction.mul_apply_one, ih]; simp

/-- For $k = 0$, $\tau_0(n)$ is the Dirichlet identity $\mathbf{1}_{n = 1}$. -/
theorem divisorCount_zero_left (n : ℕ) : divisorCount 0 n = if n = 1 then 1 else 0 := by
  rw [divisorCount_def, pow_zero]; rfl

/-- For $k = 1$, $\tau_1(n) = \zeta(n)$ equals $0$ at $n = 0$ and $1$ for $n \ge 1$. -/
theorem divisorCount_one_left (n : ℕ) : divisorCount 1 n = if n = 0 then 0 else 1 := by
  rw [divisorCount_def, pow_one, ArithmeticFunction.zeta_apply]

/-- Dirichlet convolution recurrence $\tau_{k + 1}(n) = \sum_{d \mid n} \tau_k(n / d)$. -/
theorem divisorCount_succ_eq_sum_divisors (k n : ℕ) :
    divisorCount (k + 1) n = ∑ d ∈ n.divisors, divisorCount k (n / d) := by
  rw [divisorCount_def, _root_.pow_succ', ArithmeticFunction.zeta_mul_apply,
    ← Nat.sum_div_divisors n (fun m ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) m)]
  rfl

/-- For $k = 2$, $\tau_2(n)$ coincides with the classical divisor count $\#\mathrm{divisors}(n)$. -/
theorem divisorCount_two_eq_card_divisors (n : ℕ) : divisorCount 2 n = n.divisors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [show (2 : ℕ) = 1 + 1 by rfl, divisorCount_succ_eq_sum_divisors]
    have hcongr : ∀ d ∈ n.divisors, divisorCount 1 (n / d) = 1 := fun d hd ↦ by
      have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
      rw [divisorCount_one_left, ite_eq_right_iff.mpr (fun h ↦ False.elim (hdiv_pos.ne' h))]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]

/-- Positivity $\tau_k(n) > 0$ for all $k \ge 1$ and $n \ge 1$. -/
theorem divisorCount_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < divisorCount k n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [zero_add, divisorCount_one_left, ite_eq_right_iff.mpr (by omega)]
      exact Nat.zero_lt_one
    · rw [divisorCount_succ_eq_sum_divisors]
      have h1_mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1_mem)
      rw [Nat.div_one]
      exact ih (by omega) hn

/-- **Exact $k$-tuple product representation identity** (Section 1, line 166; Section 2, line 312):
for every $k \in \mathbb{N}$ and $n \ge 1$, $\tau_k(n)$ equals the number of ordered $k$-tuples
$(d_1, \dots, d_k) \in \{1, \dots, n\}^k$ such that $d_1 \cdots d_k = n$. -/
theorem divisorCount_eq_card_prod_tuples (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    divisorCount k n =
      ((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        (fun d ↦ (∏ i, d i) = n)).card := by
  induction k generalizing n with
  | zero =>
    rw [divisorCount_zero_left]
    have huniv : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 n) = {Fin.elim0} := by
      ext d; simp only [Fintype.mem_piFinset, IsEmpty.forall_iff, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim d Fin.elim0
    rw [huniv]
    by_cases hn1 : n = 1
    · subst hn1; simp
    · simp [Ne.symm hn1, hn1]
  | succ k ih =>
    rw [divisorCount_succ_eq_sum_divisors]
    let S := (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 n).filter
      (fun d ↦ (∏ i, d i) = n)
    have hmaps : ∀ d ∈ S, d 0 ∈ n.divisors := fun d hd ↦ by
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hd
      exact Nat.mem_divisors.mpr ⟨⟨∏ j : Fin k, d j.succ, by rw [← Fin.prod_univ_succ, hd.2]⟩,
        by omega⟩
    change _ = S.card
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_dvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have hq_pos : 1 ≤ n / a := Nat.div_pos (Nat.divisor_le ha) ha_pos
    rw [ih hq_pos]
    refine Finset.card_nbij' (fun u ↦ Fin.cons a u) (fun d ↦ Fin.tail d) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hu
      simp only [S, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨⟨fun i ↦ ?_, ?_⟩, rfl⟩
      · refine Fin.cases ?_ ?_ i
        · exact ⟨ha_pos, Nat.divisor_le ha⟩
        · intro j; exact ⟨(hu.1 j).1, (hu.1 j).2.trans (Nat.div_le_self n a)⟩
      · rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ]
        rw [hu.2, Nat.mul_div_cancel' ha_dvd]
    · intro d hd
      simp only [S, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨hd_mem, hd_prod⟩, hd0⟩
      rw [Fin.prod_univ_succ, hd0] at hd_prod
      have htail_prod : (∏ j : Fin k, d j.succ) = n / a :=
        Nat.eq_div_of_mul_eq_right (by omega) hd_prod
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.tail]
      refine ⟨fun j ↦ ⟨(hd_mem j.succ).1, ?_⟩, htail_prod⟩
      have hdvd_tail : d j.succ ∣ ∏ i : Fin k, d i.succ :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      rw [htail_prod] at hdvd_tail
      exact Nat.le_of_dvd hq_pos hdvd_tail
    · intro u _; ext j; simp [Fin.tail]
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter] at hd
      ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
      simp [hd.2]

/-- Identification of `divisorCount k n` ($n \ge 1$) with the cardinality of
`PaperLib.Nat.prodTupleFiber k (n + 1) n` from
`PaperLib.NumberTheory.ExponentialSum.WeylInequality`. -/
theorem divisorCount_eq_card_prodTupleFiber (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    divisorCount k n = (PaperLib.Nat.prodTupleFiber k (n + 1) n).card := by
  rw [divisorCount_eq_card_prod_tuples k hn, PaperLib.Nat.prodTupleFiber_def,
    Finset.Ico_add_one_right_eq_Icc]

/-- Upper bound $\tau_k(n) \le \tau_2(n)^{k - 1} = (\#\mathrm{divisors}(n))^{k - 1}$ for
$k \ge 1$ and $n \ge 1$, deduced from `PaperLib.Nat.card_prodTupleFiber_le_card_divisors_pow_pred`.
-/
theorem divisorCount_le_card_divisors_pow_pred {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    divisorCount k n ≤ (n.divisors.card) ^ (k - 1) := by
  rw [divisorCount_eq_card_prodTupleFiber k hn]
  exact PaperLib.Nat.card_prodTupleFiber_le_card_divisors_pow_pred hk (n + 1) hn

/-- **Subpolynomial growth of $\tau_k(n)$** (Section 2, line 266): for every $k \in \mathbb{N}$
and every $\varepsilon > 0$, there exists $C > 0$ such that
$\tau_k(n) \le C n^\varepsilon$ for all $n \ge 1$. -/
theorem exists_divisorCount_le_mul_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (divisorCount k n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    rw [divisorCount_zero_left, one_mul]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
    split_ifs
    · simpa using h1
    · rw [Nat.cast_zero]; positivity
  · rcases eq_or_ne k 1 with rfl | hk1
    · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
      rw [divisorCount_one_left, ite_eq_right_iff.mpr (by omega), Nat.cast_one, one_mul]
      exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
    · have hk_sub_pos : 0 < (k - 1 : ℕ) := by omega
      let δ : ℝ := ε / ((k - 1 : ℕ) : ℝ)
      have hδ_pos : 0 < δ := div_pos hε (Nat.cast_pos.mpr hk_sub_pos)
      refine ⟨(Nat.divisorRpowBoundConst δ) ^ (k - 1),
        pow_pos (Nat.divisorRpowBoundConst_pos hδ_pos) _, fun n hn ↦ ?_⟩
      have h1 : (divisorCount k n : ℝ) ≤ ((n.divisors.card : ℝ)) ^ (k - 1) := by
        exact_mod_cast divisorCount_le_card_divisors_pow_pred (by omega) hn
      have h2 : (n.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst δ * (n : ℝ) ^ δ :=
        Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ_pos n
      calc (divisorCount k n : ℝ)
          ≤ ((n.divisors.card : ℝ)) ^ (k - 1) := h1
        _ ≤ (Nat.divisorRpowBoundConst δ * (n : ℝ) ^ δ) ^ (k - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h2 (k - 1)
        _ = (Nat.divisorRpowBoundConst δ) ^ (k - 1) * ((n : ℝ) ^ δ) ^ (k - 1) := mul_pow _ _ _
        _ = (Nat.divisorRpowBoundConst δ) ^ (k - 1) * (n : ℝ) ^ ε := by
            rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
              div_mul_cancel₀ ε (Nat.cast_ne_zero.mpr hk_sub_pos.ne')]

/-- **Summatory bound $\sum_{n \le x} \tau_k(n) \ll x^{1 + \varepsilon}$** (Section 2, line 278):
for every $k \in \mathbb{N}$ and $\varepsilon > 0$, there exists $C > 0$ such that
$\sum_{1 \le n \le x} \tau_k(n) \le C x^{1 + \varepsilon}$ for all $x \ge 1$. -/
theorem exists_sum_Icc_divisorCount_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (divisorCount k n : ℝ) ≤ C * x ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_divisorCount_le_mul_rpow k hε
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (divisorCount k n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, C * x ^ ε := Finset.sum_le_sum fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        have hn_le_x : (n : ℝ) ≤ x := (by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊x⌋₊).trans hfl_le
        exact (hC n hn.1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn_le_x hε.le) hC_pos.le)
    _ = (⌊x⌋₊ : ℝ) * (C * x ^ ε) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ x * (C * x ^ ε) := mul_le_mul_of_nonneg_right hfl_le (by positivity)
    _ = C * x ^ (1 + ε) := by
        rw [mul_left_comm, ← Real.rpow_one_add' (zero_le_one.trans hx) (by linarith)]

/-- Absolute summability of $\sum_{n = 1}^\infty \frac{\tau_k(n)}{n(n + 1)}$ for every
$k \in \mathbb{N}$. -/
theorem summable_divisorCount_div_mul_succ (k : ℕ) :
    Summable (fun n : ℕ ↦
      (divisorCount k (n + 1) : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) := by
  have hhalf : (0 : ℝ) < 2⁻¹ := inv_pos.mpr two_pos
  obtain ⟨C, hC_pos, hC⟩ := exists_divisorCount_le_mul_rpow k hhalf
  have hp : Summable (fun m : ℕ ↦ (m : ℝ) ^ ((2⁻¹ : ℝ) - 2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp_shift : Summable (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ ((2⁻¹ : ℝ) - 2)) :=
    ((summable_nat_add_iff 1).mpr hp).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))
    (fun n ↦ ?_) hp_shift
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  calc (divisorCount k (n + 1) : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ (2⁻¹ : ℝ)) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (hC (n + 1) (Nat.succ_pos n)) (by positivity)
    _ ≤ (C * ((n + 1 : ℕ) : ℝ) ^ (2⁻¹ : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
        refine div_le_div_of_nonneg_left (mul_nonneg hC_pos.le (by positivity)) (by positivity) ?_
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
        nlinarith
    _ = C * (((n + 1 : ℕ) : ℝ) ^ (2⁻¹ : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by norm_num; ring
    _ = C * ((n + 1 : ℕ) : ℝ) ^ ((2⁻¹ : ℝ) - 2) := by rw [← Real.rpow_sub hn1_pos]

/-- Strict positivity $C_{\tau_k} > 0$ of the asymptotic density constant for every
$k \in \mathbb{N}$. -/
theorem fractionalConst_divisorCount_pos (k : ℕ) :
    0 < fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) := by
  rw [fractionalConst_def]
  have hsum := summable_divisorCount_div_mul_succ k
  have h0 : 0 < (divisorCount k (0 + 1) : ℝ) / (((0 + 1 : ℕ) : ℝ) * ((0 + 2 : ℕ) : ℝ)) := by
    rw [zero_add, divisorCount_one_right]; norm_num
  exact lt_of_lt_of_le h0
    (hsum.le_tsum 0 fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))

/-- Exact evaluation $C_{\tau_0} = 1 / 2$. -/
theorem fractionalConst_divisorCount_zero :
    fractionalConst (fun n : ℕ ↦ (divisorCount 0 n : ℝ)) = 1 / 2 := by
  rw [fractionalConst_def, tsum_eq_single 0]
  · simp [divisorCount_one_right]
  · intro n hn
    rw [divisorCount_zero_left, ite_eq_right_iff.mpr (by omega), Nat.cast_zero, zero_div]

/-- Exact telescoping evaluation $C_{\tau_1} = 1$. -/
theorem fractionalConst_divisorCount_one :
    fractionalConst (fun n : ℕ ↦ (divisorCount 1 n : ℝ)) = 1 := by
  have hsum := summable_divisorCount_div_mul_succ 1
  rw [fractionalConst_def, ← hsum.hasSum.tsum_eq]
  refine HasSum.tsum_eq ((Summable.hasSum_iff_tendsto_nat hsum).mpr ?_)
  have hcongr : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
          (divisorCount 1 (n + 1) : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) =
        1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    have hterm : ∀ n ∈ Finset.range N,
        (divisorCount 1 (n + 1) : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) =
          1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := fun n _ ↦ by
      rw [divisorCount_one_left, ite_eq_right_iff.mpr (by omega), Nat.cast_one]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]; ring
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) N]
    simp
  simp_rw [hcongr]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Floor-fiber characterization: for $x \ge 0$ and $n, d \ge 1$, $\lfloor x / n \rfloor_+ = d$
if and only if $n \in (\lfloor x / (d + 1) \rfloor_+, \lfloor x / d \rfloor_+]$. -/
theorem mem_floor_fiber_iff {x : ℝ} (hx : 0 ≤ x) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ⌊x / (n : ℝ)⌋₊ = d ↔ n ∈ Finset.Ioc ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ ⌊x / (d : ℝ)⌋₊ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [Finset.mem_Ioc, Nat.floor_eq_iff (div_nonneg hx hn_pos.le)]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, Nat.le_floor ((le_div_iff₀ hd_pos).mpr
      (by rw [mul_comm]; exact (le_div_iff₀ hn_pos).mp hlo))⟩
    by_contra hle
    have hle' : (n : ℝ) ≤ x / ((d + 1 : ℕ) : ℝ) :=
      (by exact_mod_cast not_lt.mp hle : (n : ℝ) ≤ ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊).trans
        (Nat.floor_le (div_nonneg hx hd1_pos.le))
    have hmul := (le_div_iff₀ hd1_pos).mp hle'
    have hstrict := (div_lt_iff₀ hn_pos).mp hhi
    push_cast at hmul; linarith
  · rintro ⟨hgt, hle⟩
    have hle' : (n : ℝ) ≤ x / (d : ℝ) :=
      (by exact_mod_cast hle : (n : ℝ) ≤ ⌊x / (d : ℝ)⌋₊).trans
        (Nat.floor_le (div_nonneg hx hd_pos.le))
    have hlt_fl : x / ((d + 1 : ℕ) : ℝ) < (n : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
    have hmul := (div_lt_iff₀ hd1_pos).mp hlt_fl
    refine ⟨(le_div_iff₀ hn_pos).mpr (by rw [mul_comm]; exact (le_div_iff₀ hd_pos).mp hle'),
      (div_lt_iff₀ hn_pos).mpr (by push_cast at hmul; linarith)⟩

/-- Uniform bounded error $|S_{\tau_0}(x) - C_{\tau_0} x| \le 2$ for all $x \ge 1$ (base case
$k = 0$). -/
theorem abs_fractionalSum_divisorCount_zero_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |fractionalSum (fun n : ℕ ↦ (divisorCount 0 n : ℝ)) x -
      fractionalConst (fun n : ℕ ↦ (divisorCount 0 n : ℝ)) * x| ≤ 2 := by
  rw [fractionalConst_divisorCount_zero, fractionalSum_def]
  have hfib : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = 1) =
      Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn1, _⟩, hfl⟩
      have hm := Finset.mem_Ioc.mp ((mem_floor_fiber_iff (zero_le_one.trans hx) hn1 le_rfl).mp hfl)
      simpa using hm
    · rintro ⟨hn1, hn2⟩
      have hn_pos : 1 ≤ n := by omega
      refine ⟨⟨hn_pos, hn2⟩, (mem_floor_fiber_iff (zero_le_one.trans hx) hn_pos le_rfl).mpr ?_⟩
      simpa [Finset.mem_Ioc] using ⟨hn1, hn2⟩
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (divisorCount 0 ⌊x / (n : ℝ)⌋₊ : ℝ) =
      ((⌊x⌋₊ - ⌊x / 2⌋₊ : ℕ) : ℝ) := by
    have hcongr : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (divisorCount 0 ⌊x / (n : ℝ)⌋₊ : ℝ) = if ⌊x / (n : ℝ)⌋₊ = 1 then 1 else 0 := by
      intro n _; rw [divisorCount_zero_left]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, hfib, Finset.sum_const, Nat.card_Ioc,
      nsmul_eq_mul, mul_one]
  rw [hsum_eq, Nat.cast_sub (Nat.floor_mono (by linarith : x / 2 ≤ x)), abs_le]
  exact ⟨by linarith [Nat.lt_floor_add_one x, Nat.floor_le (by linarith : 0 ≤ x / 2)],
    by linarith [Nat.floor_le (by linarith : 0 ≤ x), Nat.lt_floor_add_one (x / 2)]⟩

/-- Uniform bounded error $|S_{\tau_1}(x) - C_{\tau_1} x| \le 2$ for all $x \ge 1$ (base case
$k = 1$, where $S_{\tau_1}(x) = \lfloor x \rfloor_+$ and $C_{\tau_1} = 1$). -/
theorem abs_fractionalSum_divisorCount_one_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |fractionalSum (fun n : ℕ ↦ (divisorCount 1 n : ℝ)) x -
      fractionalConst (fun n : ℕ ↦ (divisorCount 1 n : ℝ)) * x| ≤ 2 := by
  rw [fractionalConst_divisorCount_one, one_mul, fractionalSum_def]
  have hcongr : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (divisorCount 1 ⌊x / (n : ℝ)⌋₊ : ℝ) = 1 := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    have hpos : 1 ≤ ⌊x / (n : ℝ)⌋₊ :=
      Nat.floor_pos.mpr ((one_le_div (Nat.cast_pos.mpr hn.1)).mpr
        ((by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le (zero_le_one.trans hx))))
    rw [divisorCount_one_left, ite_eq_right_iff.mpr (by omega), Nat.cast_one]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one, abs_le]
  exact ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le (zero_le_one.trans hx)]⟩

end DivisorCount

end Papers.arxiv_2207_00923
