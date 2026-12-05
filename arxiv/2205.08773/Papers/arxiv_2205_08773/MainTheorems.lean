module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Ma, Ronghui Wu, "On a sum involving
   general arithmetic functions and the integral part function", arXiv:2205.08773,
   https://arxiv.org/abs/2205.08773. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08773.Defs
public import Papers.arxiv_2205_08773.KeyEstimate
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair
import PaperLib.NumberTheory.ExponentialSum.Monomial.VaalerSawtooth
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Main Asymptotic Theorems for Ma--Wu (arXiv:2205.08773, Sections 1, 4, and 5)

This module formalizes the main asymptotic theorems and corollaries of Jing Ma and Ronghui Wu,
*On a sum involving general arithmetic functions and the integral part function* (arXiv:2205.08773),
using standard Lean axioms only:

* `mainSeries_summable_of_rpow_bound` and `mainSeries_summable_of_bounded`: absolute convergence
  of the leading-term series $\sum_{m \ge 1} f(m) / (m^2 (m + 1))$.
* `theorem_1_1`: Theorem 1.1 (, `main.tex:272-283`, Section 4 `main.tex:454-516`),
  giving the $O(x^{1/3} \log x)$ error term when $f = \mathrm{id} \ast g$ with $g(n) \ll 1$.
* `theorem_1_2`: Theorem 1.2 (, `main.tex:289-301`, Section 5 `main.tex:519-578`),
  giving the $O(x^{1/3 + \varepsilon})$ error term when $f = \mathrm{id} \ast g$ with
  $g(n) \ll_\varepsilon n^\varepsilon$.
* `corollary_1_3`: Corollary 1.3 (`main.tex:328-336`) for
  $f = \mathrm{id} \ast \mathbb{1}_{\mathbb{P}}$.
* `corollary_totient`, `corollary_sigma`, `corollary_liouville_conv`: specializations for
  $\varphi = \mathrm{id} \ast \mu$, $\sigma = \mathrm{id} \ast \mathbb{1}$, and
  $\beta = \mathrm{id} \ast (-1)^\Omega$ (`main.tex:304-314`).
* `theorem_1_2_nonvacuous`: joint-hypothesis non-vacuity witness for `theorem_1_2`.
-/

public section

namespace Papers.arxiv_2205_08773

open scoped ArithmeticFunction

/-! ### Elementary harmonic, power-tail, and divisor-sum bounds -/

private lemma sum_Icc_inv_le_one_add_log :
    ∀ N : ℕ, 1 ≤ N → ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ)
  | 0, hN => by omega
  | 1, _ => by simp
  | N + 2, _ => by
      have ih := sum_Icc_inv_le_one_add_log (N + 1) (by omega)
      rw [show N + 2 = (N + 1) + 1 by rfl, Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at hlog
      have hstep : (((N + 2 : ℕ) : ℝ))⁻¹ = 1 - ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
        field_simp [h2.ne']; push_cast; ring
      linarith

private lemma log_le_rpow_div {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) :
    Real.log x ≤ θ⁻¹ * x ^ θ := by
  have h1 : Real.log (x ^ θ) ≤ x ^ θ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx θ)
  rw [Real.log_rpow hx] at h1
  have h2 : Real.log x ≤ θ⁻¹ * (x ^ θ - 1) := by
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθ.le)
    rwa [inv_mul_cancel_left₀ hθ.ne'] at this
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hθ.le))

private lemma rpow_neg_step_le {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    (t + 1) ^ (-1 - α) ≤ α⁻¹ * (t ^ (-α) - (t + 1) ^ (-α)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ -(u ^ (-α))) (Set.Icc t (t + 1)) := fun u hu ↦
    (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le ht hu.1).ne')).neg.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo t (t + 1),
      HasDerivAt (fun v : ℝ ↦ -(v ^ (-α))) (α * u ^ (-1 - α)) u := fun u hu ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (x := u) (p := -α)
      (Or.inl (lt_trans ht hu.1).ne')).neg
    convert h1 using 1
    rw [show -α - 1 = -1 - α by ring]; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ -(u ^ (-α)))
    (fun u ↦ α * u ^ (-1 - α)) (by linarith) hcont hderiv
  rw [show t + 1 - t = 1 by ring, div_one] at hslope
  have hpow : (t + 1) ^ (-1 - α) ≤ c ^ (-1 - α) :=
    Real.rpow_le_rpow_of_nonpos (lt_trans ht hc.1) hc.2.le (by linarith)
  rw [show t ^ (-α) - (t + 1) ^ (-α) = α * c ^ (-1 - α) by linarith,
    inv_mul_cancel_left₀ hα.ne']
  exact hpow

private lemma sum_range_nat_add_rpow_le {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α) ≤ α⁻¹ * (M : ℝ) ^ (-α) := by
  have hstep : ∀ k ∈ Finset.range K,
      ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α) ≤
        α⁻¹ * (((M + k : ℕ) : ℝ) ^ (-α) - ((M + (k + 1) : ℕ) : ℝ) ^ (-α)) := fun k _ ↦ by
    have ht : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by positivity
    have h := rpow_neg_step_le hα ht
    rw [show ((M + k + 1 : ℕ) : ℝ) = ((M + k : ℕ) : ℝ) + 1 by push_cast; ring,
      show ((M + (k + 1) : ℕ) : ℝ) = ((M + k : ℕ) : ℝ) + 1 by push_cast; ring]
    exact h
  calc ∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α)
      ≤ α⁻¹ * ∑ k ∈ Finset.range K,
          (((M + k : ℕ) : ℝ) ^ (-α) - ((M + (k + 1) : ℕ) : ℝ) ^ (-α)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
    _ = α⁻¹ * (((M + 0 : ℕ) : ℝ) ^ (-α) - ((M + K : ℕ) : ℝ) ^ (-α)) := by
        rw [Finset.sum_range_sub' (fun k ↦ ((M + k : ℕ) : ℝ) ^ (-α)) K]
    _ ≤ α⁻¹ * (M : ℝ) ^ (-α) := by
        rw [Nat.add_zero]
        have hnn : 0 ≤ ((M + K : ℕ) : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα.le)

private lemma summable_nat_add_rpow {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 1 ≤ M) :
    Summable fun k : ℕ ↦ ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α) :=
  summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (sum_range_nat_add_rpow_le hα hM)

private lemma tsum_nat_add_rpow_le {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α) ≤ α⁻¹ * (M : ℝ) ^ (-α) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (sum_range_nat_add_rpow_le hα hM)

private lemma sum_range_inv_mul_succ_le {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.range K, (((M + k + 1 : ℕ) : ℝ) * ((M + k + 2 : ℕ) : ℝ))⁻¹ ≤ (M : ℝ)⁻¹ := by
  have hterm : ∀ k ∈ Finset.range K,
      (((M + k + 1 : ℕ) : ℝ) * ((M + k + 2 : ℕ) : ℝ))⁻¹ =
        (((M + k + 1 : ℕ) : ℝ))⁻¹ - (((M + (k + 1) + 1 : ℕ) : ℝ))⁻¹ := fun k _ ↦ by
    have h1 : (((M + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have h2 : (((M + k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show M + (k + 1) + 1 = M + k + 2 by omega]
    field_simp [h1, h2]; push_cast; ring
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub' (fun k ↦ (((M + k + 1 : ℕ) : ℝ))⁻¹) K, Nat.add_zero]
  have h1 : (((M + 1 : ℕ) : ℝ))⁻¹ ≤ (M : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith)
  have h2 : 0 ≤ (((M + K + 1 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

private lemma summable_inv_mul_succ {M : ℕ} (hM : 1 ≤ M) :
    Summable fun k : ℕ ↦ (((M + k + 1 : ℕ) : ℝ) * ((M + k + 2 : ℕ) : ℝ))⁻¹ :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_mul_succ_le hM)

private lemma tsum_inv_mul_succ_le {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) * ((M + k + 2 : ℕ) : ℝ))⁻¹ ≤ (M : ℝ)⁻¹ :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_mul_succ_le hM)

private lemma norm_div_self_le_of_bounded {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g) {C₀ : ℝ} (hC₀_nn : 0 ≤ C₀)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀) {d : ℕ} (hd : 1 ≤ d) :
    ‖f d / (d : ℂ)‖ ≤ C₀ * (1 + Real.log (d : ℝ)) := by
  rw [div_self_eq_sum_divisors hfg hd]
  have hsub : d.divisors ⊆ Finset.Icc 1 d := fun m hm ↦ Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hm, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm)⟩
  calc ‖∑ m ∈ d.divisors, g m / (m : ℂ)‖
      ≤ ∑ m ∈ d.divisors, C₀ * (m : ℝ)⁻¹ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ by
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hg m (Nat.pos_of_mem_divisors hm)) (by positivity))
    _ = C₀ * ∑ m ∈ d.divisors, (m : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ C₀ * ∑ m ∈ Finset.Icc 1 d, (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) hC₀_nn
    _ ≤ C₀ * (1 + Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log d hd) hC₀_nn

private lemma norm_div_self_le_of_rpow {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g) {C₀ θ : ℝ} (hC₀_nn : 0 ≤ C₀) (hθ : 0 < θ)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ θ) {d : ℕ} (hd : 1 ≤ d) :
    ‖f d / (d : ℂ)‖ ≤ C₀ * (1 + θ⁻¹) * (d : ℝ) ^ (2 * θ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rw [div_self_eq_sum_divisors hfg hd]
  have hsub : d.divisors ⊆ Finset.Icc 1 d := fun m hm ↦ Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hm, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm)⟩
  have h1 : ‖∑ m ∈ d.divisors, g m / (m : ℂ)‖ ≤
      C₀ * (d : ℝ) ^ θ * ∑ m ∈ d.divisors, (m : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm
    have hm_le : (m : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm))
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    have hpow : (m : ℝ) ^ θ ≤ (d : ℝ) ^ θ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hθ.le
    calc ‖g m‖ * (m : ℝ)⁻¹
        ≤ (C₀ * (m : ℝ) ^ θ) * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hg m hm1) (by positivity)
      _ ≤ (C₀ * (d : ℝ) ^ θ) * (m : ℝ)⁻¹ := by gcongr
  have hlog : 1 + Real.log (d : ℝ) ≤ (1 + θ⁻¹) * (d : ℝ) ^ θ := by
    have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ θ := Real.one_le_rpow hd_ge1 hθ.le
    linarith [log_le_rpow_div hd_pos hθ]
  have hsum_le : ∑ m ∈ d.divisors, (m : ℝ)⁻¹ ≤ ∑ m ∈ Finset.Icc 1 d, (m : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  calc ‖∑ m ∈ d.divisors, g m / (m : ℂ)‖
      ≤ C₀ * (d : ℝ) ^ θ * ∑ m ∈ d.divisors, (m : ℝ)⁻¹ := h1
    _ ≤ C₀ * (d : ℝ) ^ θ * ∑ m ∈ Finset.Icc 1 d, (m : ℝ)⁻¹ := by gcongr
    _ ≤ C₀ * (d : ℝ) ^ θ * (1 + Real.log (d : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log d hd) (by positivity)
    _ ≤ C₀ * (d : ℝ) ^ θ * ((1 + θ⁻¹) * (d : ℝ) ^ θ) := by gcongr
    _ = C₀ * (1 + θ⁻¹) * ((d : ℝ) ^ θ * (d : ℝ) ^ θ) := by ring
    _ = C₀ * (1 + θ⁻¹) * (d : ℝ) ^ (2 * θ) := by rw [← Real.rpow_add hd_pos, two_mul]

/-! ### Summability and tail bounds for `mainSeries` -/

private lemma mainTerm_eq_div_self_div (f : ArithmeticFunction ℂ) (d : ℕ) (hd : 1 ≤ d) :
    f d / ((d : ℂ) ^ 2 * ((d + 1 : ℕ) : ℂ)) =
      (f d / (d : ℂ)) / ((d : ℂ) * ((d + 1 : ℕ) : ℂ)) := by
  have hne1 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne1, hne2]

/-- Absolute convergence of the leading-term series $\sum_{m \ge 1} \frac{f(m)}{m^2 (m + 1)}$
when $f = \mathrm{id} \ast g$ with $g(n) \ll_\varepsilon n^\varepsilon$. -/
theorem mainSeries_summable_of_rpow_bound {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ ε) :
    Summable fun m : ℕ ↦ f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)) := by
  obtain ⟨C₀, hC₀⟩ := hg (1 / 4) (by norm_num)
  set C₁ : ℝ := max C₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hg' : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₁ * (n : ℝ) ^ ((1 : ℝ) / 4) := fun n hn ↦
    (hC₀ n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hdom : Summable fun m : ℕ ↦
      (C₁ * (1 + ((1 : ℝ) / 4)⁻¹)) * ((m + 1 : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    have h1 := summable_nat_add_rpow (α := 1 / 2) (by norm_num) (M := 1) le_rfl
    have h2 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      exact h1.congr fun k ↦ by congr 2; omega
    exact h2.mul_left _
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [show m + 2 = (m + 1) + 1 by omega, mainTerm_eq_div_self_div f (m + 1) (by omega),
    norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hbd := norm_div_self_le_of_rpow hfg hC₁_nn (by norm_num : (0 : ℝ) < 1 / 4) hg'
    (d := m + 1) (by omega)
  have hden : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1) + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hpow : ((m + 1 : ℕ) : ℝ) ^ (2 * ((1 : ℝ) / 4)) / (((m + 1 : ℕ) : ℝ) ^ 2) =
      ((m + 1 : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [show ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_sub hm_pos]
    norm_num
  calc ‖f (m + 1) / ((m + 1 : ℕ) : ℂ)‖ / (((m + 1 : ℕ) : ℝ) * (((m + 1) + 1 : ℕ) : ℝ))
      ≤ (C₁ * (1 + ((1 : ℝ) / 4)⁻¹) * ((m + 1 : ℕ) : ℝ) ^ (2 * ((1 : ℝ) / 4))) /
          (((m + 1 : ℕ) : ℝ) * (((m + 1) + 1 : ℕ) : ℝ)) := by gcongr
    _ ≤ (C₁ * (1 + ((1 : ℝ) / 4)⁻¹) * ((m + 1 : ℕ) : ℝ) ^ (2 * ((1 : ℝ) / 4))) /
          (((m + 1 : ℕ) : ℝ) ^ 2) := by gcongr
    _ = (C₁ * (1 + ((1 : ℝ) / 4)⁻¹)) * ((m + 1 : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
        rw [mul_div_assoc, hpow]

/-- Absolute convergence of the leading-term series $\sum_{m \ge 1} \frac{f(m)}{m^2 (m + 1)}$
when $f = \mathrm{id} \ast g$ with $g(n) \ll 1$. -/
theorem mainSeries_summable_of_bounded {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg : ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀) :
    Summable fun m : ℕ ↦ f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)) := by
  obtain ⟨C₀, hC₀⟩ := hg
  refine mainSeries_summable_of_rpow_bound hfg fun ε hε ↦ ⟨max C₀ 0, fun n hn ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (Nat.one_le_cast.mpr hn) hε.le
  calc ‖g n‖ ≤ max C₀ 0 := (hC₀ n hn).trans (le_max_left _ _)
    _ = max C₀ 0 * 1 := (mul_one _).symm
    _ ≤ max C₀ 0 * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

private lemma norm_mainSeries_tail_le_of_bounded {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g) {C₀ : ℝ} (hC₀_nn : 0 ≤ C₀)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀) {M : ℕ} (hM : 1 ≤ M) :
    ‖mainSeries f - ∑ m ∈ Finset.range M,
        f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖ ≤
      C₀ * (5 + Real.log (M : ℝ)) * (M : ℝ)⁻¹ := by
  set term : ℕ → ℂ := fun m ↦ f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))
  have hsum : Summable term := mainSeries_summable_of_bounded hfg ⟨C₀, hg⟩
  have hsub : mainSeries f - ∑ m ∈ Finset.range M, term m = ∑' k : ℕ, term (M + k) := by
    rw [mainSeries_def, ← hsum.sum_add_tsum_nat_add M, add_sub_cancel_left]
    congr 1; ext k; rw [add_comm]
  rw [hsub]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  set a : ℕ → ℝ := fun k ↦
    C₀ * (1 + Real.log (M : ℝ)) * (((M + k + 1 : ℕ) : ℝ) * ((M + k + 2 : ℕ) : ℝ))⁻¹
  set b : ℕ → ℝ := fun k ↦
    2 * C₀ * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((M + k + 1 : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ))
  have ha_sum : Summable a := (summable_inv_mul_succ hM).mul_left _
  have hb_sum : Summable b := (summable_nat_add_rpow (by norm_num) hM).mul_left _
  have hpt : ∀ k : ℕ, ‖term (M + k)‖ ≤ a k + b k := fun k ↦ by
    set d : ℕ := M + k + 1
    have hd1 : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hrew : term (M + k) = (f d / (d : ℂ)) / ((d : ℂ) * ((d + 1 : ℕ) : ℂ)) := by
      simp only [term, d, show M + k + 2 = M + k + 1 + 1 by omega]
      exact mainTerm_eq_div_self_div f (M + k + 1) (by omega)
    rw [hrew, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hbd := norm_div_self_le_of_bounded hfg hC₀_nn hg hd1
    have hlog_split : Real.log (d : ℝ) = Real.log (M : ℝ) + Real.log ((d : ℝ) / (M : ℝ)) := by
      rw [Real.log_div hd_pos.ne' hM_pos.ne']; ring
    have hlog_rat : Real.log ((d : ℝ) / (M : ℝ)) ≤ 2 * ((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 2) := by
      simpa using log_le_rpow_div (div_pos hd_pos hM_pos) (by norm_num : (0 : ℝ) < 1 / 2)
    have hden : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hrpow_id : ((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 2) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
        (M : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
      have hdiv_eq : ((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 2) =
          (M : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.div_rpow hd_pos.le hM_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hM_pos.le, mul_comm]
      rw [hdiv_eq]
      calc (M : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 2) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
          ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 2) / ((d : ℝ) ^ 2) := by gcongr
        _ = (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((d : ℝ) ^ ((1 : ℝ) / 2) / ((d : ℝ) ^ (2 : ℝ))) := by
            norm_cast; ring
        _ = (M : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
            rw [← Real.rpow_sub hd_pos]; norm_num
    calc ‖f d / (d : ℂ)‖ / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
        ≤ (C₀ * (1 + Real.log (d : ℝ))) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by gcongr
      _ = C₀ * (1 + Real.log (M : ℝ)) * ((d : ℝ) * ((d + 1 : ℕ) : ℝ))⁻¹ +
            C₀ * (Real.log ((d : ℝ) / (M : ℝ)) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) := by
          rw [hlog_split]; ring
      _ ≤ C₀ * (1 + Real.log (M : ℝ)) * ((d : ℝ) * ((d + 1 : ℕ) : ℝ))⁻¹ +
            (2 * C₀) * (((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 2) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) := by
          have h1 : C₀ * (Real.log ((d : ℝ) / (M : ℝ)) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) ≤
              (2 * C₀) *
                (((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 2) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) := by
            calc C₀ * (Real.log ((d : ℝ) / (M : ℝ)) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))
                ≤ C₀ * ((2 * ((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 2)) /
                    ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) := by gcongr
              _ = (2 * C₀) *
                    (((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 2) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) := by
                  ring
          linarith
      _ ≤ C₀ * (1 + Real.log (M : ℝ)) * ((d : ℝ) * ((d + 1 : ℕ) : ℝ))⁻¹ +
            (2 * C₀) * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by gcongr
      _ = a k + b k := by
          simp only [a, b, d, show M + k + 2 = M + k + 1 + 1 by omega]; ring
  have hnorm_sum : Summable (fun k ↦ ‖term (M + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (ha_sum.add hb_sum)
  calc ‖∑' k : ℕ, term (M + k)‖
      ≤ ∑' k : ℕ, ‖term (M + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ (∑' k : ℕ, a k) + (∑' k : ℕ, b k) :=
        (hnorm_sum.tsum_le_tsum hpt (ha_sum.add hb_sum)).trans_eq (ha_sum.tsum_add hb_sum)
    _ = C₀ * (1 + Real.log (M : ℝ)) *
          (∑' k : ℕ, (((M + k + 1 : ℕ) : ℝ) * ((M + k + 2 : ℕ) : ℝ))⁻¹) +
        2 * C₀ * (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑' k : ℕ, ((M + k + 1 : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
        simp only [a, b, tsum_mul_left]
    _ ≤ C₀ * (1 + Real.log (M : ℝ)) * (M : ℝ)⁻¹ +
        2 * C₀ * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (((1 / 2 : ℝ)⁻¹) * (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have h1 := tsum_inv_mul_succ_le hM
        have h2 := tsum_nat_add_rpow_le (α := 1 / 2) (by norm_num) hM
        have hlogM_nn : 0 ≤ 1 + Real.log (M : ℝ) := by linarith [Real.log_nonneg hM_ge1]
        gcongr
    _ = C₀ * (5 + Real.log (M : ℝ)) * (M : ℝ)⁻¹ := by
        have hmul : (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-(1 / 2 : ℝ)) = (M : ℝ)⁻¹ := by
          rw [← Real.rpow_add hM_pos]; norm_num; rw [Real.rpow_neg_one]
        rw [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num]
        calc C₀ * (1 + Real.log (M : ℝ)) * (M : ℝ)⁻¹ +
              2 * C₀ * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (M : ℝ) ^ (-(1 / 2 : ℝ)))
            = C₀ * (1 + Real.log (M : ℝ)) * (M : ℝ)⁻¹ +
              4 * C₀ * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = C₀ * (5 + Real.log (M : ℝ)) * (M : ℝ)⁻¹ := by rw [hmul]; ring

private lemma norm_mainSeries_tail_le_of_rpow {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg_all : ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ ε)
    {C₀ θ : ℝ} (hC₀_nn : 0 ≤ C₀) (hθ0 : 0 < θ) (hθ1 : 2 * θ < 1)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ θ) {M : ℕ} (hM : 1 ≤ M) :
    ‖mainSeries f - ∑ m ∈ Finset.range M,
        f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖ ≤
      C₀ * (1 + θ⁻¹) * (1 - 2 * θ)⁻¹ * (M : ℝ) ^ (2 * θ - 1) := by
  set term : ℕ → ℂ := fun m ↦ f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))
  have hsum : Summable term := mainSeries_summable_of_rpow_bound hfg hg_all
  have hsub : mainSeries f - ∑ m ∈ Finset.range M, term m = ∑' k : ℕ, term (M + k) := by
    rw [mainSeries_def, ← hsum.sum_add_tsum_nat_add M, add_sub_cancel_left]
    congr 1; ext k; rw [add_comm]
  rw [hsub]
  set α : ℝ := 1 - 2 * θ
  have hα : 0 < α := by simp only [α]; linarith
  set C₁ : ℝ := C₀ * (1 + θ⁻¹)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hdom : Summable fun k : ℕ ↦ C₁ * ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α) :=
    (summable_nat_add_rpow hα hM).mul_left C₁
  have hpt : ∀ k : ℕ, ‖term (M + k)‖ ≤ C₁ * ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α) := fun k ↦ by
    set d : ℕ := M + k + 1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hrew : term (M + k) = (f d / (d : ℂ)) / ((d : ℂ) * ((d + 1 : ℕ) : ℂ)) := by
      simp only [term, d, show M + k + 2 = M + k + 1 + 1 by omega]
      exact mainTerm_eq_div_self_div f (M + k + 1) (by omega)
    rw [hrew, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hbd := norm_div_self_le_of_rpow hfg hC₀_nn hθ0 hg (by omega : 1 ≤ d)
    have hden : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    calc ‖f d / (d : ℂ)‖ / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
        ≤ (C₁ * (d : ℝ) ^ (2 * θ)) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ (C₁ * (d : ℝ) ^ (2 * θ)) / ((d : ℝ) ^ 2) := by gcongr
      _ = C₁ * ((d : ℝ) ^ (2 * θ) / ((d : ℝ) ^ (2 : ℝ))) := by norm_cast; ring
      _ = C₁ * (d : ℝ) ^ (-1 - α) := by
          rw [← Real.rpow_sub hd_pos, show 2 * θ - 2 = -1 - α by simp only [α]; ring]
  have hnorm_sum : Summable (fun k ↦ ‖term (M + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
  calc ‖∑' k : ℕ, term (M + k)‖
      ≤ ∑' k : ℕ, ‖term (M + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ C₁ * ∑' k : ℕ, ((M + k + 1 : ℕ) : ℝ) ^ (-1 - α) :=
        (hnorm_sum.tsum_le_tsum hpt hdom).trans_eq tsum_mul_left
    _ ≤ C₁ * (α⁻¹ * (M : ℝ) ^ (-α)) :=
        mul_le_mul_of_nonneg_left (tsum_nat_add_rpow_le hα hM) hC₁_nn
    _ = C₀ * (1 + θ⁻¹) * (1 - 2 * θ)⁻¹ * (M : ℝ) ^ (2 * θ - 1) := by
        simp only [C₁, α, show -(1 - 2 * θ) = 2 * θ - 1 by ring]; ring

/-! ### Exact hyperbola decomposition and dyadic splitting -/

private lemma floorDivSumHigh_eq_main_sub_add (f : ArithmeticFunction ℂ) {x : ℝ} (hx : 1 ≤ x)
    {M : ℕ} (hM : 1 ≤ M) :
    floorDivSumHigh f x (⌊x / ((M : ℝ) + 1)⌋₊ : ℝ) =
      (x : ℂ) * (∑ m ∈ Finset.range M,
          f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))) -
        (∑ m ∈ Finset.Icc 1 M,
          (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / (m : ℝ)) : ℂ)) +
        (∑ m ∈ Finset.Icc 1 M,
          (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + 1)) : ℂ)) := by
  set N₁ : ℕ := ⌊x / ((M : ℝ) + 1)⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [floorDivSumHigh_def, Nat.floor_natCast]
  have hmaps : ∀ n ∈ Finset.Ioc N₁ ⌊x⌋₊, ⌊x / (n : ℝ)⌋₊ ∈ Finset.Icc 1 M := fun n hn ↦ by
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hn.2
    have h1 : 1 ≤ ⌊x / (n : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
      (by rw [Nat.cast_one, one_le_div hn_pos]; exact hn_le_x)
    have hgt : x / ((M : ℝ) + 1) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hn.1
    have hlt : x / (n : ℝ) < (M : ℝ) + 1 := by rwa [div_lt_iff₀ hn_pos, ← div_lt_iff₀' hM1_pos]
    have h2 : ⌊x / (n : ℝ)⌋₊ < M + 1 := by
      rw [Nat.floor_lt (by positivity)]; exact_mod_cast hlt
    exact ⟨h1, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊) hmaps]
  have hfiber : ∀ m ∈ Finset.Icc 1 M,
      (Finset.Ioc N₁ ⌊x⌋₊).filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = m) =
        Finset.Ioc ⌊x / ((m : ℝ) + 1)⌋₊ ⌊x / (m : ℝ)⌋₊ := fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; constructor
    · rintro ⟨⟨hn1, _⟩, hfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlo : (m : ℝ) ≤ x / (n : ℝ) := hfl ▸ Nat.floor_le (by positivity)
      have hhi : x / (n : ℝ) < (m : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one (x / (n : ℝ))
      exact ⟨by rw [Nat.floor_lt (by positivity), div_lt_iff₀ hm1_pos, mul_comm]
                exact (div_lt_iff₀ hn_pos).mp hhi,
             by rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hm_pos, mul_comm]
                exact (le_div_iff₀ hn_pos).mp hlo⟩
    · rintro ⟨hlo, hhi⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN1_le : N₁ ≤ ⌊x / ((m : ℝ) + 1)⌋₊ := Nat.floor_mono
        (div_le_div_of_nonneg_left hx0 hm1_pos (by exact_mod_cast Nat.add_le_add_right hm.2 1))
      have hhi_le : ⌊x / (m : ℝ)⌋₊ ≤ ⌊x⌋₊ :=
        Nat.floor_mono (div_le_self hx0 (Nat.one_le_cast.mpr hm.1))
      have hlo' : x / ((m : ℝ) + 1) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hlo
      have hhi' : (n : ℝ) ≤ x / (m : ℝ) := (Nat.le_floor_iff (by positivity)).mp hhi
      refine ⟨⟨lt_of_le_of_lt hN1_le hlo, hhi.trans hhi_le⟩,
        (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩⟩
      · rw [le_div_iff₀ hn_pos, mul_comm]; exact (le_div_iff₀ hm_pos).mp hhi'
      · rw [div_lt_iff₀ hn_pos, mul_comm]; exact (div_lt_iff₀ hm1_pos).mp hlo'
  have hstep1 :
      ∑ m ∈ Finset.Icc 1 M,
        ∑ n ∈ (Finset.Ioc N₁ ⌊x⌋₊).filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = m),
          f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ) =
      ∑ m ∈ Finset.Icc 1 M,
        (f m / (m : ℂ)) * (((⌊x / (m : ℝ)⌋₊ : ℝ) - (⌊x / ((m : ℝ) + 1)⌋₊ : ℝ)) : ℂ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hm; omega)
    have hconst : ∑ n ∈ (Finset.Ioc N₁ ⌊x⌋₊).filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = m),
          f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ) =
        ∑ _n ∈ Finset.Ioc ⌊x / ((m : ℝ) + 1)⌋₊ ⌊x / (m : ℝ)⌋₊, f m / (m : ℂ) := by
      rw [← hfiber m hm]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
    rw [hconst, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]
    congr 1
    have hle : ⌊x / ((m : ℝ) + 1)⌋₊ ≤ ⌊x / (m : ℝ)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_left hx0 hm_pos (by linarith))
    exact_mod_cast Nat.cast_sub (R := ℝ) hle
  rw [hstep1]
  have hstep2 :
      ∑ m ∈ Finset.Icc 1 M,
        (f m / (m : ℂ)) * (((⌊x / (m : ℝ)⌋₊ : ℝ) - (⌊x / ((m : ℝ) + 1)⌋₊ : ℝ)) : ℂ) =
      ∑ m ∈ Finset.Icc 1 M,
        ((x : ℂ) * (f m / ((m : ℂ) ^ 2 * ((m : ℂ) + 1))) -
          (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / (m : ℝ)) : ℂ) +
          (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + 1)) : ℂ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hm; omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_sub, CircleMethod.natFloor_sub_natFloor_eq_sub_sawtooth
      (div_nonneg hx0 hm_pos.le) (div_nonneg hx0 hm1_pos.le)]
    have hdiff : x / (m : ℝ) - x / ((m : ℝ) + 1) = x / ((m : ℝ) * ((m : ℝ) + 1)) := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    rw [hdiff]; push_cast
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hm; omega)
    have hm1C : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast hm1_pos.ne'
    field_simp [hmC, hm1C]
  rw [hstep2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2; congr 1
  refine Finset.sum_nbij (fun m ↦ m - 1) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp⟩
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
    push_cast; rfl

private lemma sum_range_dyadic_eq_Ioc (F : ℕ → ℂ) (M : ℕ) :
    ∀ J : ℕ,
      ∑ j ∈ Finset.range J,
          ∑ m ∈ Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊ ⌊2 * ((M : ℝ) / (2 : ℝ) ^ (j + 1))⌋₊,
            F m =
        ∑ m ∈ Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ M, F m
  | 0 => by simp
  | J + 1 => by
      rw [Finset.sum_range_succ, sum_range_dyadic_eq_Ioc F M J,
        show 2 * ((M : ℝ) / (2 : ℝ) ^ (J + 1)) = (M : ℝ) / (2 : ℝ) ^ J by rw [pow_succ]; ring]
      have hle1 : ⌊(M : ℝ) / (2 : ℝ) ^ (J + 1)⌋₊ ≤ ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity)
          (by rw [pow_succ]; linarith [pow_pos (two_pos (α := ℝ)) J]))
      have hle2 : ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ ≤ M :=
        Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg M) (one_le_pow₀ (by norm_num)))
      have hdisj : Disjoint (Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ (J + 1)⌋₊ ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊)
          (Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ M) := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_Ioc] at ha1 ha2; omega
      have hunion : Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ (J + 1)⌋₊ ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ ∪
          Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ M =
          Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ (J + 1)⌋₊ M := by
        ext a; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      rw [add_comm, ← Finset.sum_union hdisj, hunion]

private lemma sum_Icc_sawtooth_eq_low_add_dyadic (f : ArithmeticFunction ℂ) (δ x : ℝ)
    (M J : ℕ) :
    ∑ m ∈ Finset.Icc 1 M,
        (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ) =
      (∑ m ∈ Finset.Icc 1 ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊,
        (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ)) +
      ∑ j ∈ Finset.range J, dyadicSawtoothSum f δ x ((M : ℝ) / (2 : ℝ) ^ (j + 1)) := by
  have hdyad :
      ∑ j ∈ Finset.range J, dyadicSawtoothSum f δ x ((M : ℝ) / (2 : ℝ) ^ (j + 1)) =
        ∑ m ∈ Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ M,
          (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ) := by
    simp only [dyadicSawtoothSum_def]; exact sum_range_dyadic_eq_Ioc _ M J
  rw [hdyad]
  have hle : ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ ≤ M :=
    Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg M) (one_le_pow₀ (by norm_num)))
  have hdisj : Disjoint (Finset.Icc 1 ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊)
      (Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ M) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha1 ha2; omega
  have hunion : Finset.Icc 1 ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ ∪
      Finset.Ioc ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊ M = Finset.Icc 1 M := by
    ext a; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_union hdisj, hunion]

/-! ### Shared dyadic parameter and geometric-series bounds -/

private lemma four_le_rpow_one_third {x : ℝ} (hx : 64 ≤ x) : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
  rw [show (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) by
    rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
  exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [show (x ^ ((1 : ℝ) / 3)) ^ 3 = (x ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast,
    ← Real.rpow_mul hx]; norm_num

private lemma one_le_log_of_ge_64 {x : ℝ} (hx : 64 ≤ x) : (1 : ℝ) ≤ Real.log x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))]
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_le_log (by norm_num) hx]

private lemma dyadic_params_bounds {x : ℝ} (hx : 64 ≤ x) :
    4 ≤ ⌊x ^ ((1 : ℝ) / 3)⌋₊ ∧
    2 * ⌊x ^ ((1 : ℝ) / 3)⌋₊ ≤ ⌊x / x ^ ((1 : ℝ) / 3)⌋₊ ∧
    16 ≤ ⌊x / x ^ ((1 : ℝ) / 3)⌋₊ ∧
    x / (2 * x ^ ((1 : ℝ) / 3)) ≤ (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ∧
    (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ x / x ^ ((1 : ℝ) / 3) ∧
    (⌊x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤
      (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) /
        (2 : ℝ) ^ Nat.log 2 (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ / ⌊x ^ ((1 : ℝ) / 3)⌋₊) ∧
    (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) /
        (2 : ℝ) ^ Nat.log 2 (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ / ⌊x ^ ((1 : ℝ) / 3)⌋₊) ≤
      2 * x ^ ((1 : ℝ) / 3) ∧
    (Nat.log 2 (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ / ⌊x ^ ((1 : ℝ) / 3)⌋₊) : ℝ) ≤ 2 * Real.log x := by
  set N_f : ℝ := x ^ ((1 : ℝ) / 3)
  set M : ℕ := ⌊x / N_f⌋₊
  set K : ℕ := ⌊N_f⌋₊
  set J : ℕ := Nat.log 2 (M / K)
  have hx_pos : 0 < x := by linarith
  have hNf4 : 4 ≤ N_f := four_le_rpow_one_third hx
  have hNf_pos : 0 < N_f := by linarith
  have hcube : N_f ^ 3 = x := rpow_one_third_cube hx_pos.le
  have hdiv : x / N_f = N_f ^ 2 := by rw [div_eq_iff hNf_pos.ne']; linarith [hcube]
  have hK4 : 4 ≤ K := (Nat.le_floor_iff hNf_pos.le).mpr (by exact_mod_cast hNf4)
  have hK_le_Nf : (K : ℝ) ≤ N_f := Nat.floor_le hNf_pos.le
  have hM_le : (M : ℝ) ≤ x / N_f := Nat.floor_le (div_nonneg hx_pos.le hNf_pos.le)
  have hM16 : 16 ≤ M := (Nat.le_floor_iff (by positivity)).mpr (by rw [hdiv]; push_cast; nlinarith)
  have h2K_le_M : 2 * K ≤ M :=
    (Nat.le_floor_iff (by positivity)).mpr (by rw [hdiv]; push_cast; nlinarith)
  have hM_ge_half : x / (2 * N_f) ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x / N_f)
    have h1 : 1 ≤ x / (2 * N_f) := by
      rw [show x / (2 * N_f) = (x / N_f) / 2 by ring, hdiv]; nlinarith
    have h2 : x / (2 * N_f) = x / N_f - x / (2 * N_f) := by ring
    linarith
  have hMK_ge2 : 2 ≤ M / K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hpow_le : 2 ^ J ≤ M / K := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : M / K < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) (M / K)
  have hmul_le : 2 ^ J * K ≤ M := (Nat.le_div_iff_mul_le (by omega)).mp hpow_le
  have hM_lt : M < 2 ^ (J + 1) * K := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt_pow
  have hK_le_div : (K : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ J := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact_mod_cast hmul_le
  have hdiv_le_2Nf : (M : ℝ) / (2 : ℝ) ^ J ≤ 2 * N_f := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (M : ℝ) ≤ (2 : ℝ) ^ (J + 1) * (K : ℝ) := by exact_mod_cast hM_lt.le
    rw [pow_succ] at h1; nlinarith [pow_pos (two_pos (α := ℝ)) J]
  have hJ_le : (J : ℝ) ≤ 2 * Real.log x := by
    have h2J_le_M : (2 : ℝ) ^ J ≤ (M : ℝ) := by
      exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (by omega)) hmul_le
    have h2J_le_x : (2 : ℝ) ^ J ≤ x :=
      h2J_le_M.trans (hM_le.trans (div_le_self hx_pos.le (by linarith)))
    have hlog := Real.log_le_log (by positivity) h2J_le_x
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))]
    nlinarith
  exact ⟨hK4, h2K_le_M, hM16, hM_ge_half, hM_le, hK_le_div, hdiv_le_2Nf, hJ_le⟩

private lemma dyadic_Dj_bounds {x : ℝ} (hx : 64 ≤ x) {j : ℕ}
    (hj : j ∈ Finset.range (Nat.log 2 (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ / ⌊x ^ ((1 : ℝ) / 3)⌋₊))) :
    1 ≤ (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) / (2 : ℝ) ^ (j + 1) ∧
    (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) / (2 : ℝ) ^ (j + 1) ≤ x := by
  have hx_pos : 0 < x := by linarith
  have hNf4 : 4 ≤ x ^ ((1 : ℝ) / 3) := four_le_rpow_one_third hx
  have ⟨hK4, _, _, _, hM_le, hK_le_div, _, _⟩ := dyadic_params_bounds hx
  have hj_lt : j < Nat.log 2 (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ / ⌊x ^ ((1 : ℝ) / 3)⌋₊) :=
    Finset.mem_range.mp hj
  have hpow_le : (2 : ℝ) ^ (j + 1) ≤
      (2 : ℝ) ^ Nat.log 2 (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ / ⌊x ^ ((1 : ℝ) / 3)⌋₊) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlo : (⌊x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) / (2 : ℝ) ^ (j + 1) :=
    hK_le_div.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_le)
  have hK1 : (1 : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊x ^ ((1 : ℝ) / 3)⌋₊ by omega)
  have hhi : (⌊x / x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) / (2 : ℝ) ^ (j + 1) ≤ x :=
    (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
      (hM_le.trans (div_le_self hx_pos.le (by linarith)))
  exact ⟨hK1.trans hlo, hhi⟩

private lemma dyadic_sum_rhs_le {x : ℝ} (hx : 64 ≤ x) :
    let N_f : ℝ := x ^ ((1 : ℝ) / 3)
    let M : ℕ := ⌊x / N_f⌋₊
    let K : ℕ := ⌊N_f⌋₊
    let J : ℕ := Nat.log 2 (M / K)
    ∑ j ∈ Finset.range J,
      ((x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
          ((1 + (1 : ℝ) / 2)⁻¹) +
        x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) *
          Real.log x +
        x⁻¹ * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ 2) ≤
      20 * (x ^ ((1 : ℝ) / 3) * Real.log x) := by
  intro N_f M K J
  have hx_pos : 0 < x := by linarith
  have hNf4 : 4 ≤ N_f := four_le_rpow_one_third hx
  have hNf_pos : 0 < N_f := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := one_le_log_of_ge_64 hx
  have hparams := dyadic_params_bounds hx
  have hM16 : 16 ≤ M := hparams.2.2.1
  have hM_le : (M : ℝ) ≤ x / N_f := hparams.2.2.2.2.1
  have hK_le_div : (K : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ J := hparams.2.2.2.2.2.1
  have hJ_le : (J : ℝ) ≤ 2 * Real.log x := hparams.2.2.2.2.2.2.2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS1 :
      ∑ j ∈ Finset.range J,
        (x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
          ((1 + (1 : ℝ) / 2)⁻¹) ≤
        2 * (x ^ ((1 : ℝ) / 3) * Real.log x) := by
    have hconst : ∀ j ∈ Finset.range J,
        (x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
          ((1 + (1 : ℝ) / 2)⁻¹) = x ^ ((1 : ℝ) / 3) := fun j _ ↦ by
      rw [show -((1 : ℝ) / 2) + (1 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
        ← Real.rpow_mul hx_pos.le]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (J : ℝ) * x ^ ((1 : ℝ) / 3)
        ≤ (2 * Real.log x) * x ^ ((1 : ℝ) / 3) := by gcongr
      _ = 2 * (x ^ ((1 : ℝ) / 3) * Real.log x) := by ring
  have hS2 :
      ∑ j ∈ Finset.range J,
        x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) *
          Real.log x ≤
        8 * (x ^ ((1 : ℝ) / 3) * Real.log x) := by
    set q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hq_pos : 0 < q := by positivity
    have hq_le : q ≤ 3 / 4 := by
      have hsq : q ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [show q ^ 2 = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith
    have hK_ge_half : N_f / 2 ≤ (K : ℝ) := by linarith [Nat.lt_floor_add_one N_f]
    have hbase_pos : 0 < (M : ℝ) / (2 : ℝ) ^ J := by positivity
    have hterm : ∀ j ∈ Finset.range J,
        x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) *
          Real.log x =
        (x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ J) ^ (-(1 / 2 : ℝ)) * Real.log x) *
          q ^ (J - 1 - j) := fun j hj ↦ by
      have hj_lt : j < J := Finset.mem_range.mp hj
      rw [show -2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num]
      have hsplit : (M : ℝ) / (2 : ℝ) ^ (j + 1) =
          ((M : ℝ) / (2 : ℝ) ^ J) * (2 : ℝ) ^ (J - 1 - j) := by
        have hpow : (2 : ℝ) ^ J = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (J - 1 - j) := by
          rw [← pow_add, show j + 1 + (J - 1 - j) = J by omega]
        rw [hpow]; field_simp [pow_ne_zero _ (two_ne_zero (α := ℝ))]
      rw [hsplit, Real.mul_rpow hbase_pos.le (by positivity)]
      have hqpow : ((2 : ℝ) ^ (J - 1 - j)) ^ (-(1 / 2 : ℝ)) = q ^ (J - 1 - j) := by
        rw [show ((2 : ℝ) ^ (J - 1 - j)) = (2 : ℝ) ^ ((J - 1 - j : ℕ) : ℝ) by norm_cast,
          ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
        norm_cast
      rw [hqpow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range J, q ^ (J - 1 - j) ≤ 4 := by
      have href : ∑ j ∈ Finset.range J, q ^ (J - 1 - j) = ∑ k ∈ Finset.range J, q ^ k := by
        simpa using Finset.sum_range_reflect (fun k ↦ q ^ k) J
      rw [href, geom_sum_eq (by linarith)]
      have h1mq : 1 / 4 ≤ 1 - q := by linarith
      have hnum : 1 - q ^ J ≤ 1 := by linarith [pow_nonneg hq_pos.le J]
      have hne1 : q - 1 ≠ 0 := by linarith
      have hne2 : 1 - q ≠ 0 := by linarith
      calc (q ^ J - 1) / (q - 1) = (1 - q ^ J) / (1 - q) := by field_simp [hne1, hne2]; ring
        _ ≤ 1 / (1 / 4) := div_le_div₀ zero_le_one hnum (by norm_num) h1mq
        _ = 4 := by norm_num
    have hbase_bd : ((M : ℝ) / (2 : ℝ) ^ J) ^ (-(1 / 2 : ℝ)) ≤ 2 * x ^ (-(1 / 6 : ℝ)) := by
      have h1 : ((M : ℝ) / (2 : ℝ) ^ J) ^ (-(1 / 2 : ℝ)) ≤ (N_f / 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hK_ge_half.trans hK_le_div) (by norm_num)
      have h2 : (N_f / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 / 6 : ℝ)) := by
        rw [Real.div_rpow hNf_pos.le two_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg two_pos.le, neg_neg, show N_f = x ^ ((1 : ℝ) / 3) from rfl,
          ← Real.rpow_mul hx_pos.le]; ring_nf
      have hsqrt2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
        have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [show ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
      calc ((M : ℝ) / (2 : ℝ) ^ J) ^ (-(1 / 2 : ℝ))
          ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 / 6 : ℝ)) := h2 ▸ h1
        _ ≤ 2 * x ^ (-(1 / 6 : ℝ)) := by gcongr
    have hlog_nn : 0 ≤ Real.log x := by linarith
    calc (x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ J) ^ (-(1 / 2 : ℝ)) * Real.log x) *
          ∑ j ∈ Finset.range J, q ^ (J - 1 - j)
        ≤ (x ^ ((1 : ℝ) / 2) * ((M : ℝ) / (2 : ℝ) ^ J) ^ (-(1 / 2 : ℝ)) * Real.log x) * 4 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (x ^ ((1 : ℝ) / 2) * (2 * x ^ (-(1 / 6 : ℝ))) * Real.log x) * 4 := by gcongr
      _ = 8 * ((x ^ ((1 : ℝ) / 2) * x ^ (-(1 / 6 : ℝ))) * Real.log x) := by ring
      _ = 8 * (x ^ ((1 : ℝ) / 3) * Real.log x) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hS3 :
      ∑ j ∈ Finset.range J, x⁻¹ * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ 2 ≤
        x ^ ((1 : ℝ) / 3) * Real.log x := by
    have hterm : ∀ j ∈ Finset.range J,
        x⁻¹ * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ 2 =
          (x⁻¹ * (M : ℝ) ^ 2 * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ j := fun j _ ↦ by
      have hpow4 : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm (j + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
      rw [div_pow, hpow4, div_eq_mul_inv, mul_inv, one_div, inv_pow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num),
        show ((1 / 4 : ℝ) ^ J - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ J) by ring]
      have hnn : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
      linarith
    have hMsq : x⁻¹ * (M : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 3) := by
      have hcube : N_f ^ 3 = x := rpow_one_third_cube hx_pos.le
      have hdiv : x / N_f = N_f ^ 2 := by rw [div_eq_iff hNf_pos.ne']; linarith [hcube]
      have h2 : x⁻¹ * (x / N_f) ^ 2 = N_f := by
        rw [hdiv]; field_simp [hx_pos.ne']
        exact hcube
      calc x⁻¹ * (M : ℝ) ^ 2 ≤ x⁻¹ * (x / N_f) ^ 2 := by gcongr
        _ = N_f := h2
    calc (x⁻¹ * (M : ℝ) ^ 2 * (1 / 4 : ℝ)) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j
        ≤ (x⁻¹ * (M : ℝ) ^ 2 * (1 / 4 : ℝ)) * (4 / 3) := by gcongr
      _ = (1 / 3 : ℝ) * (x⁻¹ * (M : ℝ) ^ 2) := by ring
      _ ≤ x ^ ((1 : ℝ) / 3) := by nlinarith [hMsq, hNf_pos]
      _ ≤ x ^ ((1 : ℝ) / 3) * Real.log x := le_mul_of_one_le_right hNf_pos.le hlog_ge1
  have hNf_log_nn : 0 ≤ x ^ ((1 : ℝ) / 3) * Real.log x := by positivity
  linarith

/-! ### Shared decomposition, low-sum, and small-range bounds -/

private lemma norm_floorDivSum_sub_le_six_terms (f : ArithmeticFunction ℂ) {x : ℝ} (hx : 64 ≤ x) :
    let N_f : ℝ := x ^ ((1 : ℝ) / 3)
    let M : ℕ := ⌊x / N_f⌋₊
    let K : ℕ := ⌊N_f⌋₊
    let J : ℕ := Nat.log 2 (M / K)
    let N₁ : ℕ := ⌊x / ((M : ℝ) + 1)⌋₊
    let L : ℕ := ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊
    ‖floorDivSum f x - (x : ℂ) * mainSeries f‖ ≤
      ‖floorDivSumLow f x (N₁ : ℝ)‖ +
      x * ‖mainSeries f - ∑ m ∈ Finset.range M,
          f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖ +
      ‖∑ m ∈ Finset.Icc 1 L, (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / (m : ℝ)) : ℂ)‖ +
      ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f 0 x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖ +
      ‖∑ m ∈ Finset.Icc 1 L, (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + 1)) : ℂ)‖ +
      ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f 1 x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖ := by
  intro N_f M K J N₁ L
  have hx0 : 0 ≤ x := by linarith
  have hM16 : 16 ≤ M := (dyadic_params_bounds hx).2.2.1
  have hN₁_le_x : (N₁ : ℝ) ≤ x :=
    (Nat.floor_le (by positivity)).trans (div_le_self hx0 (by linarith))
  rw [floorDivSum_eq_low_add_high f hN₁_le_x,
    floorDivSumHigh_eq_main_sub_add f (by linarith) (by omega : 1 ≤ M)]
  have h0 := sum_Icc_sawtooth_eq_low_add_dyadic f 0 x M J
  have h1 := sum_Icc_sawtooth_eq_low_add_dyadic f 1 x M J
  simp only [add_zero] at h0
  rw [h0, h1]
  set S_low := floorDivSumLow f x (N₁ : ℝ)
  set S_tail := (x : ℂ) * (mainSeries f - ∑ m ∈ Finset.range M,
      f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)))
  set A0 := ∑ m ∈ Finset.Icc 1 L, (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / (m : ℝ)) : ℂ)
  set B0 := ∑ j ∈ Finset.range J, dyadicSawtoothSum f 0 x ((M : ℝ) / (2 : ℝ) ^ (j + 1))
  set A1 := ∑ m ∈ Finset.Icc 1 L, (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + 1)) : ℂ)
  set B1 := ∑ j ∈ Finset.range J, dyadicSawtoothSum f 1 x ((M : ℝ) / (2 : ℝ) ^ (j + 1))
  have halg : S_low + ((x : ℂ) * (∑ m ∈ Finset.range M,
        f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))) - (A0 + B0) + (A1 + B1)) -
      (x : ℂ) * mainSeries f = S_low - S_tail - A0 - B0 + A1 + B1 := by simp only [S_tail]; ring
  rw [halg]
  have hn_tail : ‖S_tail‖ = x * ‖mainSeries f - ∑ m ∈ Finset.range M,
      f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖ := by
    simp only [S_tail, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
  have hB0 : ‖B0‖ ≤ ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f 0 x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖ :=
    norm_sum_le _ _
  have hB1 : ‖B1‖ ≤ ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f 1 x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖ :=
    norm_sum_le _ _
  have htri : ‖S_low - S_tail - A0 - B0 + A1 + B1‖ ≤
      ‖S_low‖ + ‖S_tail‖ + ‖A0‖ + ‖B0‖ + ‖A1‖ + ‖B1‖ := by
    have t1 := norm_add_le (S_low - S_tail - A0 - B0 + A1) B1
    have t2 := norm_add_le (S_low - S_tail - A0 - B0) A1
    have t3 := norm_sub_le (S_low - S_tail - A0) B0
    have t4 := norm_sub_le (S_low - S_tail) A0
    have t5 := norm_sub_le S_low S_tail
    linarith
  linarith

private lemma norm_low_and_small_le {f : ArithmeticFunction ℂ} {x B : ℝ} (hx : 64 ≤ x)
    (hB_nn : 0 ≤ B) (hpt : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → ‖f d / (d : ℂ)‖ ≤ B) :
    let N_f : ℝ := x ^ ((1 : ℝ) / 3)
    let M : ℕ := ⌊x / N_f⌋₊
    let K : ℕ := ⌊N_f⌋₊
    let J : ℕ := Nat.log 2 (M / K)
    let N₁ : ℕ := ⌊x / ((M : ℝ) + 1)⌋₊
    let L : ℕ := ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊
    ‖floorDivSumLow f x (N₁ : ℝ)‖ ≤ N_f * B ∧
      ∀ δ : ℝ, ‖∑ m ∈ Finset.Icc 1 L,
          (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ)‖ ≤ N_f * B := by
  intro N_f M K J N₁ L
  have hx_pos : 0 < x := by linarith
  have hNf4 : 4 ≤ N_f := four_le_rpow_one_third hx
  have hcube : N_f ^ 3 = x := rpow_one_third_cube hx_pos.le
  have hsq : 16 ≤ N_f ^ 2 := by nlinarith
  have h2Nf_le_x : 2 * N_f ≤ x := by nlinarith
  have hdiv_le_2Nf : (M : ℝ) / (2 : ℝ) ^ J ≤ 2 * N_f := (dyadic_params_bounds hx).2.2.2.2.2.2.1
  constructor
  · rw [floorDivSumLow_def, Nat.floor_natCast]
    have hN₁_le : (N₁ : ℝ) ≤ N_f := by
      have h1 : (N₁ : ℝ) ≤ x / ((M : ℝ) + 1) := Nat.floor_le (by positivity)
      have h2 : x / N_f < (M : ℝ) + 1 := Nat.lt_floor_add_one (x / N_f)
      have h3 : x / ((M : ℝ) + 1) ≤ N_f := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ (by linarith : 0 < N_f)).mp h2]
      exact h1.trans h3
    calc ‖∑ n ∈ Finset.Icc 1 N₁, f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 N₁, ‖f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N₁, B := Finset.sum_le_sum fun n hn ↦ by
          simp only [Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (by linarith)
          have hd1 : 1 ≤ ⌊x / (n : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
            (by rw [Nat.cast_one, one_le_div hn_pos]; exact hn_le_x)
          have hd_le_x : (⌊x / (n : ℝ)⌋₊ : ℝ) ≤ x :=
            (Nat.floor_le (by positivity)).trans (div_le_self hx_pos.le (Nat.one_le_cast.mpr hn.1))
          exact hpt _ hd1 hd_le_x
      _ = (N₁ : ℝ) * B := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N₁ + 1 - 1 = N₁ by omega]
      _ ≤ N_f * B := mul_le_mul_of_nonneg_right hN₁_le hB_nn
  · intro δ
    have hL_le : (L : ℝ) ≤ 2 * N_f := (Nat.floor_le (by positivity)).trans hdiv_le_2Nf
    calc ‖∑ m ∈ Finset.Icc 1 L,
            (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ)‖
        ≤ ∑ m ∈ Finset.Icc 1 L,
            ‖(f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 L, ((1 / 2) * B) := Finset.sum_le_sum fun m hm ↦ by
          simp only [Finset.mem_Icc] at hm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hpt m hm.1 ((Nat.cast_le.mpr hm.2).trans (hL_le.trans h2Nf_le_x))
          have h2 := CircleMethod.abs_sawtooth_le_half (x / ((m : ℝ) + δ))
          calc ‖f m / (m : ℂ)‖ * |CircleMethod.sawtooth (x / ((m : ℝ) + δ))|
              ≤ B * (1 / 2) := mul_le_mul h1 h2 (abs_nonneg _) hB_nn
            _ = (1 / 2) * B := by ring
      _ = (L : ℝ) * ((1 / 2) * B) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show L + 1 - 1 = L by omega]
      _ ≤ (2 * N_f) * ((1 / 2) * B) := mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = N_f * B := by ring

/-! ### Main theorems -/

/-- If $f = \mathrm{id} \ast g$ with $g(n) \ll 1$ for $n \ge 1$, then
$$\sum_{1 \le n \le x} \frac{f(\lfloor x / n \rfloor)}{\lfloor x / n \rfloor}
  = x \sum_{m \ge 1} \frac{f(m)}{m^2 (m + 1)} + O(x^{1/3} \log x)$$
as $x \to \infty$. -/
theorem theorem_1_1 {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg : ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀) :
    (fun x : ℝ ↦ floorDivSum f x - (x : ℂ) * mainSeries f) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) * Real.log x) := by
  obtain ⟨C₀_raw, hC₀_raw⟩ := hg
  set C₀ : ℝ := max C₀_raw 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hg' : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ := fun n hn ↦ (hC₀_raw n hn).trans (le_max_left _ _)
  obtain ⟨C_ep0, hC_ep0, hbd0⟩ := proposition_3_1_bounded hfg ⟨C₀, hg'⟩ (δ := 0) le_rfl
    CircleMethod.isFiniteJetExponentPair_half_half
  obtain ⟨C_ep1, hC_ep1, hbd1⟩ := proposition_3_1_bounded hfg ⟨C₀, hg'⟩ (δ := 1) zero_le_one
    CircleMethod.isFiniteJetExponentPair_half_half
  set C_tot : ℝ := 18 * C₀ + 20 * C_ep0 + 20 * C_ep1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, Filter.eventually_atTop.mpr ⟨64, fun x hx ↦ ?_⟩⟩
  have hx_pos : 0 < x := by linarith
  have hNf4 : 4 ≤ x ^ ((1 : ℝ) / 3) := four_le_rpow_one_third hx
  have hlog_ge1 : 1 ≤ Real.log x := one_le_log_of_ge_64 hx
  rw [Real.norm_of_nonneg (show 0 ≤ x ^ ((1 : ℝ) / 3) * Real.log x by positivity)]
  set N_f : ℝ := x ^ ((1 : ℝ) / 3)
  set M : ℕ := ⌊x / N_f⌋₊
  set K : ℕ := ⌊N_f⌋₊
  set J : ℕ := Nat.log 2 (M / K)
  set N₁ : ℕ := ⌊x / ((M : ℝ) + 1)⌋₊
  set L : ℕ := ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊
  have hparams := dyadic_params_bounds hx
  have hM16 : 16 ≤ M := hparams.2.2.1
  have hM_ge_half : x / (2 * N_f) ≤ (M : ℝ) := hparams.2.2.2.1
  have hM_le : (M : ℝ) ≤ x / N_f := hparams.2.2.2.2.1
  have hsix := norm_floorDivSum_sub_le_six_terms f hx
  have ⟨hlow, hsmall⟩ := norm_low_and_small_le (f := f) hx
    (show 0 ≤ 2 * C₀ * Real.log x by positivity) (fun d hd1 hd_le_x ↦ by
      have h1 := norm_div_self_le_of_bounded hfg hC₀_nn hg' hd1
      have hlog : Real.log (d : ℝ) ≤ Real.log x :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) hd_le_x
      nlinarith)
  have htail : x * ‖mainSeries f - ∑ m ∈ Finset.range M,
      f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖ ≤
      12 * C₀ * (N_f * Real.log x) := by
    have h1 := norm_mainSeries_tail_le_of_bounded hfg hC₀_nn hg' (by omega : 1 ≤ M)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_le_x : (M : ℝ) ≤ x := hM_le.trans (div_le_self hx_pos.le (by linarith))
    have hlogM : Real.log (M : ℝ) ≤ Real.log x := Real.log_le_log hM_pos hM_le_x
    have hxM : x * (M : ℝ)⁻¹ ≤ 2 * N_f := by
      rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
      linarith [(div_le_iff₀ (by linarith : 0 < 2 * N_f)).mp hM_ge_half]
    calc x * ‖mainSeries f - ∑ m ∈ Finset.range M,
            f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖
        ≤ C₀ * (5 + Real.log (M : ℝ)) * (x * (M : ℝ)⁻¹) := by
          calc _ ≤ x * (C₀ * (5 + Real.log (M : ℝ)) * (M : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left h1 hx_pos.le
            _ = _ := by ring
      _ ≤ C₀ * (6 * Real.log x) * (2 * N_f) := by
          have h5 : 0 ≤ 5 + Real.log (M : ℝ) := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (show 1 ≤
              M by omega))]
          have h56 : 5 + Real.log (M : ℝ) ≤ 6 * Real.log x := by linarith
          gcongr
      _ = 12 * C₀ * (N_f * Real.log x) := by ring
  have hdyad : ∀ (δ C_ep : ℝ), 0 < C_ep →
      (∀ {x' D : ℝ}, 1 ≤ D → D ≤ x' →
        ‖dyadicSawtoothSum f δ x' D‖ ≤
          C_ep * ((x' ^ ((1 : ℝ) / 2) * D ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
              ((1 + (1 : ℝ) / 2)⁻¹) +
            x' ^ ((1 : ℝ) / 2) * D ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) * Real.log x' +
            x'⁻¹ * D ^ 2)) →
      ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f δ x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖ ≤
        20 * C_ep * (N_f * Real.log x) := fun δ C_ep hCep hbd ↦ by
    calc ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f δ x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖
        ≤ C_ep * ∑ j ∈ Finset.range J,
            ((x ^ ((1 : ℝ) / 2) *
                ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
                ((1 + (1 : ℝ) / 2)⁻¹) +
              x ^ ((1 : ℝ) / 2) *
                ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) * Real.log x +
              x⁻¹ * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j hj ↦
            hbd (dyadic_Dj_bounds hx hj).1 (dyadic_Dj_bounds hx hj).2
      _ ≤ C_ep * (20 * (N_f * Real.log x)) :=
          mul_le_mul_of_nonneg_left (dyadic_sum_rhs_le hx) hCep.le
      _ = 20 * C_ep * (N_f * Real.log x) := by ring
  have hdyad0 := hdyad 0 C_ep0 hC_ep0 hbd0
  have hdyad1 := hdyad 1 C_ep1 hC_ep1 hbd1
  have hs0 := hsmall 0
  simp only [add_zero] at hs0
  have hs1 := hsmall 1
  calc ‖floorDivSum f x - (x : ℂ) * mainSeries f‖
      ≤ N_f * (2 * C₀ * Real.log x) + 12 * C₀ * (N_f * Real.log x) +
          N_f * (2 * C₀ * Real.log x) + 20 * C_ep0 * (N_f * Real.log x) +
          N_f * (2 * C₀ * Real.log x) + 20 * C_ep1 * (N_f * Real.log x) := by linarith
    _ = C_tot * (x ^ ((1 : ℝ) / 3) * Real.log x) := by simp only [C_tot, N_f]; ring

/-- If $f = \mathrm{id} \ast g$ with $g(n) \ll_\varepsilon n^\varepsilon$ for every
$\varepsilon > 0$, then for every $\varepsilon > 0$,
$$\sum_{1 \le n \le x} \frac{f(\lfloor x / n \rfloor)}{\lfloor x / n \rfloor}
  = x \sum_{m \ge 1} \frac{f(m)}{m^2 (m + 1)} + O(x^{1/3 + \varepsilon})$$
as $x \to \infty$. -/
theorem theorem_1_2 {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ ε)
    {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ floorDivSum f x - (x : ℂ) * mainSeries f) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3 + ε)) := by
  set θ : ℝ := min (ε / 4) (1 / 8)
  have hθ0 : 0 < θ := lt_min (by linarith) (by norm_num)
  have hθ_le_eps : 2 * θ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 8 : ℝ)]
  have hθ1 : 2 * θ < 1 := by linarith [min_le_right (ε / 4) (1 / 8 : ℝ)]
  obtain ⟨C₀_raw, hC₀_raw⟩ := hg θ hθ0
  set C₀ : ℝ := max C₀_raw 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hg' : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ θ := fun n hn ↦
    (hC₀_raw n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨C_ep0, hC_ep0, hbd0⟩ := proposition_3_1_eps hfg hg (δ := 0) le_rfl
    CircleMethod.isFiniteJetExponentPair_half_half hθ0
  obtain ⟨C_ep1, hC_ep1, hbd1⟩ := proposition_3_1_eps hfg hg (δ := 1) zero_le_one
    CircleMethod.isFiniteJetExponentPair_half_half hθ0
  set C_f : ℝ := C₀ * (1 + θ⁻¹)
  have hC_f_nn : 0 ≤ C_f := by positivity
  set C_tot : ℝ := 3 * C_f + 2 * C_f * (1 - 2 * θ)⁻¹ + 20 * θ⁻¹ * (C_ep0 + C_ep1)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, Filter.eventually_atTop.mpr ⟨64, fun x hx ↦ ?_⟩⟩
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  have hNf4 : 4 ≤ x ^ ((1 : ℝ) / 3) := four_le_rpow_one_third hx
  rw [Real.norm_of_nonneg (show 0 ≤ x ^ ((1 : ℝ) / 3 + ε) by positivity)]
  set N_f : ℝ := x ^ ((1 : ℝ) / 3)
  set M : ℕ := ⌊x / N_f⌋₊
  set K : ℕ := ⌊N_f⌋₊
  set J : ℕ := Nat.log 2 (M / K)
  set N₁ : ℕ := ⌊x / ((M : ℝ) + 1)⌋₊
  set L : ℕ := ⌊(M : ℝ) / (2 : ℝ) ^ J⌋₊
  have hparams := dyadic_params_bounds hx
  have hM16 : 16 ≤ M := hparams.2.2.1
  have hM_ge_half : x / (2 * N_f) ≤ (M : ℝ) := hparams.2.2.2.1
  have hM_le : (M : ℝ) ≤ x / N_f := hparams.2.2.2.2.1
  have hNf_x2θ : N_f * x ^ (2 * θ) ≤ x ^ ((1 : ℝ) / 3 + ε) := by
    rw [show N_f * x ^ (2 * θ) = x ^ ((1 : ℝ) / 3 + 2 * θ) by
      simp only [N_f, ← Real.rpow_add hx_pos]]
    exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hsix := norm_floorDivSum_sub_le_six_terms f hx
  have ⟨hlow0, hsmall0⟩ := norm_low_and_small_le (f := f) hx
    (show 0 ≤ C_f * x ^ (2 * θ) by positivity) (fun d hd1 hd_le_x ↦
      (norm_div_self_le_of_rpow hfg hC₀_nn hθ0 hg' hd1).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_x (by positivity)) hC_f_nn))
  have hNfB_le : N_f * (C_f * x ^ (2 * θ)) ≤ C_f * x ^ ((1 : ℝ) / 3 + ε) := by
    calc N_f * (C_f * x ^ (2 * θ)) = C_f * (N_f * x ^ (2 * θ)) := by ring
      _ ≤ C_f * x ^ ((1 : ℝ) / 3 + ε) := mul_le_mul_of_nonneg_left hNf_x2θ hC_f_nn
  have htail : x * ‖mainSeries f - ∑ m ∈ Finset.range M,
      f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖ ≤
      2 * C_f * (1 - 2 * θ)⁻¹ * x ^ ((1 : ℝ) / 3 + ε) := by
    have h1 := norm_mainSeries_tail_le_of_rpow hfg hg hC₀_nn hθ0 hθ1 hg' (by omega : 1 ≤ M)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM2θ : (M : ℝ) ^ (2 * θ) ≤ x ^ (2 * θ) := Real.rpow_le_rpow hM_pos.le
      (hM_le.trans (div_le_self hx_pos.le (by linarith))) (by positivity)
    have hxM : x * (M : ℝ)⁻¹ ≤ 2 * N_f := by
      rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
      linarith [(div_le_iff₀ (by linarith : 0 < 2 * N_f)).mp hM_ge_half]
    have hpow_split : (M : ℝ) ^ (2 * θ - 1) = (M : ℝ) ^ (2 * θ) * (M : ℝ)⁻¹ := by
      rw [Real.rpow_sub hM_pos, Real.rpow_one, div_eq_mul_inv]
    calc x * ‖mainSeries f - ∑ m ∈ Finset.range M,
            f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))‖
        ≤ C_f * (1 - 2 * θ)⁻¹ * ((x * (M : ℝ)⁻¹) * (M : ℝ) ^ (2 * θ)) := by
          calc _ ≤ x * (C_f * (1 - 2 * θ)⁻¹ * (M : ℝ) ^ (2 * θ - 1)) :=
                mul_le_mul_of_nonneg_left h1 hx_pos.le
            _ = _ := by rw [hpow_split]; ring
      _ ≤ C_f * (1 - 2 * θ)⁻¹ * ((2 * N_f) * x ^ (2 * θ)) := by
          have : 0 < 1 - 2 * θ := by linarith
          gcongr
      _ = 2 * C_f * (1 - 2 * θ)⁻¹ * (N_f * x ^ (2 * θ)) := by ring
      _ ≤ 2 * C_f * (1 - 2 * θ)⁻¹ * x ^ ((1 : ℝ) / 3 + ε) := by
          have : 0 < 1 - 2 * θ := by linarith
          exact mul_le_mul_of_nonneg_left hNf_x2θ (by positivity)
  have hlog_xθ : x ^ θ * (N_f * Real.log x) ≤ θ⁻¹ * x ^ ((1 : ℝ) / 3 + ε) := by
    have hlog := log_le_rpow_div hx_pos hθ0
    calc x ^ θ * (N_f * Real.log x)
        ≤ x ^ θ * (N_f * (θ⁻¹ * x ^ θ)) := by gcongr
      _ = θ⁻¹ * (N_f * (x ^ θ * x ^ θ)) := by ring
      _ = θ⁻¹ * (N_f * x ^ (2 * θ)) := by rw [← Real.rpow_add hx_pos, two_mul]
      _ ≤ θ⁻¹ * x ^ ((1 : ℝ) / 3 + ε) := mul_le_mul_of_nonneg_left hNf_x2θ (by positivity)
  have hdyad : ∀ (δ C_ep : ℝ), 0 < C_ep →
      (∀ {x' D : ℝ}, 1 ≤ D → D ≤ x' →
        ‖dyadicSawtoothSum f δ x' D‖ ≤
          C_ep * D ^ θ * ((x' ^ ((1 : ℝ) / 2) * D ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
              ((1 + (1 : ℝ) / 2)⁻¹) +
            x' ^ ((1 : ℝ) / 2) * D ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) * Real.log x' +
            x'⁻¹ * D ^ 2)) →
      ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f δ x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖ ≤
        20 * θ⁻¹ * C_ep * x ^ ((1 : ℝ) / 3 + ε) := fun δ C_ep hCep hbd ↦ by
    have hpt : ∀ j ∈ Finset.range J,
        ‖dyadicSawtoothSum f δ x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖ ≤
          (C_ep * x ^ θ) * ((x ^ ((1 : ℝ) / 2) *
              ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
              ((1 + (1 : ℝ) / 2)⁻¹) +
            x ^ ((1 : ℝ) / 2) *
              ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) * Real.log x +
            x⁻¹ * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ 2) := fun j hj ↦ by
      have ⟨hD1, hDx⟩ := dyadic_Dj_bounds hx hj
      have hD_pow : ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ θ ≤ x ^ θ :=
        Real.rpow_le_rpow (by linarith) hDx hθ0.le
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
      exact (hbd hD1 hDx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD_pow hCep.le) (by positivity))
    calc ∑ j ∈ Finset.range J, ‖dyadicSawtoothSum f δ x ((M : ℝ) / (2 : ℝ) ^ (j + 1))‖
        ≤ (C_ep * x ^ θ) * ∑ j ∈ Finset.range J,
            ((x ^ ((1 : ℝ) / 2) *
                ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-((1 : ℝ) / 2) + (1 : ℝ) / 2)) ^
                ((1 + (1 : ℝ) / 2)⁻¹) +
              x ^ ((1 : ℝ) / 2) *
                ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (-2 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) * Real.log x +
              x⁻¹ * ((M : ℝ) / (2 : ℝ) ^ (j + 1)) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (C_ep * x ^ θ) * (20 * (N_f * Real.log x)) :=
          mul_le_mul_of_nonneg_left (dyadic_sum_rhs_le hx) (by positivity)
      _ = 20 * C_ep * (x ^ θ * (N_f * Real.log x)) := by ring
      _ ≤ 20 * C_ep * (θ⁻¹ * x ^ ((1 : ℝ) / 3 + ε)) :=
          mul_le_mul_of_nonneg_left hlog_xθ (by positivity)
      _ = 20 * θ⁻¹ * C_ep * x ^ ((1 : ℝ) / 3 + ε) := by ring
  have hdyad0 := hdyad 0 C_ep0 hC_ep0 hbd0
  have hdyad1 := hdyad 1 C_ep1 hC_ep1 hbd1
  have hs0 := (hsmall0 0).trans hNfB_le
  simp only [add_zero] at hs0
  have hs1 := (hsmall0 1).trans hNfB_le
  have hlow := hlow0.trans hNfB_le
  calc ‖floorDivSum f x - (x : ℂ) * mainSeries f‖
      ≤ C_f * x ^ ((1 : ℝ) / 3 + ε) + 2 * C_f * (1 - 2 * θ)⁻¹ * x ^ ((1 : ℝ) / 3 + ε) +
          C_f * x ^ ((1 : ℝ) / 3 + ε) + 20 * θ⁻¹ * C_ep0 * x ^ ((1 : ℝ) / 3 + ε) +
          C_f * x ^ ((1 : ℝ) / 3 + ε) + 20 * θ⁻¹ * C_ep1 * x ^ ((1 : ℝ) / 3 + ε) := by linarith
    _ = C_tot * x ^ ((1 : ℝ) / 3 + ε) := by simp only [C_tot]; ring

/-! ### Corollaries and joint-hypothesis non-vacuity witnesses -/

/-- Asymptotic formula for the convolution $f = \mathrm{id} \ast \mathbb{1}_{\mathbb{P}}$:
$$\sum_{1 \le n \le x} \frac{f(\lfloor x / n \rfloor)}{\lfloor x / n \rfloor}
  = x \sum_{m \ge 1} \frac{f(m)}{m^2 (m + 1)} + O(x^{1/3} \log x)$$
as $x \to \infty$. -/
theorem corollary_1_3 :
    (fun x : ℝ ↦ floorDivSum (idArith * primeIndicator) x -
      (x : ℂ) * mainSeries (idArith * primeIndicator)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) * Real.log x) :=
  theorem_1_1 rfl ⟨1, fun n _ ↦ norm_primeIndicator_le_one n⟩

/-- Specialization to Euler's totient function $\varphi = \mathrm{id} \ast \mu$. -/
theorem corollary_totient :
    (fun x : ℝ ↦ floorDivSum (idArith * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) x -
      (x : ℂ) * mainSeries (idArith * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) * Real.log x) := by
  refine theorem_1_1 rfl ⟨1, fun n _ ↦ ?_⟩
  rw [ArithmeticFunction.intCoe_apply]
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

/-- Specialization to the sum-of-divisors function $\sigma = \mathrm{id} \ast \mathbb{1}$. -/
theorem corollary_sigma :
    (fun x : ℝ ↦ floorDivSum (idArith * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) x -
      (x : ℂ) * mainSeries (idArith * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) * Real.log x) := by
  refine theorem_1_1 rfl ⟨1, fun n hn ↦ ?_⟩
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
  simp

/-- Specialization to the Liouville convolution $\beta = \mathrm{id} \ast (-1)^{\Omega}$. -/
theorem corollary_liouville_conv :
    (fun x : ℝ ↦ floorDivSum (idArith * (ArithmeticFunction.liouville : ArithmeticFunction ℂ)) x -
      (x : ℂ) * mainSeries (idArith * (ArithmeticFunction.liouville : ArithmeticFunction ℂ)))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) * Real.log x) := by
  refine theorem_1_1 rfl ⟨1, fun n hn ↦ ?_⟩
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.liouville_apply (by omega)]
  push_cast
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-- Non-vacuity witness showing that the hypotheses of the polynomial-growth asymptotic theorem
are jointly inhabited on the non-degenerate convolution $f = \mathrm{id} \ast
\mathbb{1}_{\mathbb{P}}$
with $\varepsilon = 1 / 6$. -/
theorem theorem_1_2_nonvacuous :
    ∃ (f g : ArithmeticFunction ℂ) (ε : ℝ),
      f = idArith * g ∧
      (∀ ε' : ℝ, 0 < ε' → ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C₀ * (n : ℝ) ^ ε') ∧
      0 < ε ∧
      (fun x : ℝ ↦ floorDivSum f x - (x : ℂ) * mainSeries f) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3 + ε)) := by
  have hg : ∀ ε' : ℝ, 0 < ε' → ∃ C₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ‖primeIndicator n‖ ≤ C₀ * (n : ℝ) ^ ε' :=
    fun ε' hε' ↦ ⟨1, fun n hn ↦ by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε' := Real.one_le_rpow (Nat.one_le_cast.mpr hn) hε'.le
      linarith [norm_primeIndicator_le_one n]⟩
  exact ⟨idArith * primeIndicator, primeIndicator, 1 / 6, rfl, hg, by norm_num,
    theorem_1_2 rfl hg (by norm_num)⟩

end Papers.arxiv_2205_08773
