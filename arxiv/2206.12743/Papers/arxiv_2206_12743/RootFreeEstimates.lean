module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12743.EulerCofactor

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2206_12743.ContourLemmas
import Papers.arxiv_2206_12743.SelbergDelange

/-!
# Root-Free Factor Estimates, Auxiliary Polynomials, and Shifted Asymptotics (`arxiv-2206.12743`)

Pointwise upper bounds and uniform saddle-point asymptotics (proved under standard Lean axioms) for
`rootFreeMonicOmegaCount` ($N'(n, j)$), the odd–even decomposition sums `headRootFreeSum` ($T_1$)
and `tailRootFreeSum` ($T_2$), the tail estimate $T_2 \ll_B q^{n - k} (n - k)^{q - 2}$, the
auxiliary polynomial `polyQ` ($Q_j(X)$) and its derivative bounds, and the shifted asymptotic for
$N'(n + j - k, j)$ from Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`). For `deriv (polyQ F j) X` at
`j = 1`, `if 2 ≤ j then X ^ (j - 2) / ((j - 2).factorial : ℝ) else 0` reflects $1 / (-1)! = 0$
without natural-number subtraction truncation `(1 - 2 : ℕ) = 0`.

## Main declarations

* `exists_rootFreeMonicOmegaCount_le_of_pos`, `exists_eventually_rootFreeMonicOmegaCount_le`:
  uniform upper bound $N'(n, j) \le C q^n n^{q + \eta - 1} (q + \eta)^{-j}$ for $\delta \in (0, 1)$
  and $\eta \in (0, q^2 - q - \delta]$.
* `headRootFreeSum`, `tailRootFreeSum`, `monicOmegaCount_eq_headRootFreeSum_add_tailRootFreeSum`,
  `exists_tailRootFreeSum_le`: head and tail sums $T_1, T_2$ at the cutoff $e q \log(n - k)$, exact
  partition $N(n, k) = T_1 + T_2$ for $1 \le k \le n / 2$, and uniform tail bound
  $T_2 \le C q^{n - k} (n - k)^{q - 2}$ for $q > 2$ and $k \le n / B$ ($B \ge 2$).
* `polyQ`, `polyQ_eq_sum_antidiagonal`, `ofReal_polyQ`, `hasDerivAt_polyQ`, `differentiable_polyQ`,
  `deriv_polyQ`: auxiliary polynomial $Q_j(X)$, antidiagonal representation, complex coercion over
  finite fields, differentiability, and exact derivative formula.
* `exists_rootFreeMonicOmegaCount_sub_polyQ_le`,
  `exists_eventually_rootFreeMonicOmegaCount_sub_polyQ_le`: uniform saddle-point estimate for
  $N'(n, j)$ when $q > 2$ and $j \le e q \log n$.
* `exists_norm_iteratedDeriv_rootFreeEulerH_div_factorial_le`,
  `exists_norm_iteratedDeriv_rootFreeEulerH_le`, `exists_abs_polyQ_le`,
  `exists_abs_deriv_polyQ_le`: Cauchy derivative bound $\|h^{(m)}(0) / m!\| \le C (2.9 q)^{-m}$ and
  uniform factorial-monomial bounds on $Q_j(X)$ and $Q_j'(X)$ for $q > 2$ and $1 \le j \le e q X$.
* `exists_rootFreeMonicOmegaCount_shift_sub_le`: uniform shifted asymptotic for $N'(n + j - k, j)$
  when $q > 2$, $k < n$, and $j \le e q \log(n - k)$.
* `monicOmegaCount_zmod_three_four_two_split`, `zmod_three_shifted_rootFree_witness`: concrete
  `ZMod 3` benchmark split and joint hypothesis non-vacuity witness.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`):
  * `\label{l8}` and `\label{li}` (lines 473–476 & 727–729):
    `exists_rootFreeMonicOmegaCount_le_of_pos`, `exists_eventually_rootFreeMonicOmegaCount_le`.
  * `\label{l9}` (lines 470–494 & 582–586): `headRootFreeSum`, `tailRootFreeSum`,
    `monicOmegaCount_eq_headRootFreeSum_add_tailRootFreeSum`, `exists_tailRootFreeSum_le`.
  * `\label{l13}` and `\label{lm}` (lines 496–501 & 780–832): `polyQ`, `polyQ_eq_sum_antidiagonal`,
    `ofReal_polyQ`, `hasDerivAt_polyQ`, `differentiable_polyQ`, `deriv_polyQ`,
    `exists_rootFreeMonicOmegaCount_shift_sub_le`.
  * `\label{l11}`, and `\label{X}` (lines 503–506 & 730–756):
    `exists_rootFreeMonicOmegaCount_sub_polyQ_le`,
    `exists_eventually_rootFreeMonicOmegaCount_sub_polyQ_le`.
  * `\label{l12}` and `\label{lk}` (lines 507–512 & 758–777):
    `exists_norm_iteratedDeriv_rootFreeEulerH_div_factorial_le`,
    `exists_norm_iteratedDeriv_rootFreeEulerH_le`, `exists_abs_polyQ_le`,
    `exists_abs_deriv_polyQ_le`.

## Formalization Notes

* **Field-size condition $q > 2$ (`2 < Nat.card F`) in `\label{l11}`, and
  `\label{l13}` (`arXiv:2206.12743`)**: While `\label{l10}`, Remark `\label{Y}`,
  Appendix `\label{X}` (line 739, $e q < q^2$), and Appendix `\label{lk}` (line 761, $2.9 q < q^2$
  for $q \ge 3$) note the restriction $q > 2$, the standalone restatable statements of
  `\label{l11}`, and `\label{l13}` do not state $q > 2$ explicitly. Over `ZMod 2`
  ($q = 2$), $h(z) = (1 - z / 4)^{-1} H_3(z)$ has a simple pole at $z = 4$ with $H_3(4) > 0$, so
  none of the three statements holds at $q = 2$; machine-checked counterexamples are proved in
  `Papers/arxiv_2206_12743/CharacteristicTwoSharpness.lean` and documented in
  `README.md#formalization-notes`.
* **Regime condition $k \le n / B$ ($B \ge 2$) in `\label{l9}` (`arXiv:2206.12743`)**: The
  statement of `\label{l9}` writes $T_2 \ll_B q^{n - k} (n - k)^{q - 2}$ while leaving $B \ge 2$
  and $k \le n / B$ from `\label{l10}` implicit (invoking $k \le n / B$ on line 492 of its proof);
  a counterexample over `ZMod 3` when $n - k$ is bounded as $k \to \infty$ is proved in
  `Papers/arxiv_2206_12743/ErrataCounterexamples.lean` and documented in
  `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Pointwise Upper Bound on `rootFreeMonicOmegaCount` -/

section PointwiseUpperBound

/-- Pointwise upper bound on `rootFreeMonicOmegaCount F n j` ($N'(n, j)$) for every `n ≥ 1`,
uniform in `η ∈ (0, q ^ 2 - q - δ]` and `j : ℕ` for any fixed `δ ∈ (0, 1)`. -/
theorem exists_rootFreeMonicOmegaCount_le_of_pos (F : Type*) [Field F] [Finite F]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ η : ℝ, 0 < η → η ≤ (Nat.card F : ℝ) ^ 2 - (Nat.card F : ℝ) - δ →
        ∀ j : ℕ,
          (rootFreeMonicOmegaCount F n j : ℝ) ≤
            C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ ((Nat.card F : ℝ) + η - 1) *
              (1 / ((Nat.card F : ℝ) + η)) ^ j := by
  have hq2_cast : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := by linarith
  set R : ℝ := q ^ 2 - δ
  have hR_pos : 0 < R := by
    have hq_sq : 4 ≤ q ^ 2 := by nlinarith
    dsimp only [R]; linarith [hδ1]
  have hR_lt : R < q ^ 2 := by dsimp only [R]; linarith [hδ0]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_rootFreeOmegaMoment_sub_le (F := F) hR_lt
  let K : Set ℂ := Metric.closedBall 0 R
  have hcont_zh : ContinuousOn (fun z : ℂ ↦ ‖z * rootFreeEulerH F z‖) K :=
    (continuousOn_id.mul ((differentiableOn_rootFreeEulerH F).continuousOn.mono
      (Metric.closedBall_subset_ball hR_lt))).norm
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hR_pos.le) hcont_zh
  set M : ℝ := ‖z₀ * rootFreeEulerH F z₀‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  refine ⟨M + C₁, by positivity, fun n hn η hη0 hη_le j ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  set x : ℝ := q + η
  have hx_pos : 0 < x := add_pos hq_pos hη0
  have hx_le : x ≤ R := by dsimp only [x, R]; linarith
  by_cases hjn : n < j
  · rw [rootFreeMonicOmegaCount_eq_zero_of_lt (by omega : n < 2 * j), Nat.cast_zero]
    positivity
  · have hj_lt : j < n + 1 := by omega
    have hx_norm : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]; exact hx_le
    have hzh_le : ‖(x : ℂ) * rootFreeEulerH F (x : ℂ)‖ ≤ M := hz₀_max (by simpa [K] using hx_norm)
    have herr := hC₁ n hn (x : ℂ) hx_norm
    rw [Complex.ofReal_re] at herr
    have hlead_norm :
        ‖(x : ℂ) * rootFreeEulerH F (x : ℂ) * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ ((x : ℂ) - 1)‖ ≤
          M * q ^ n * (n : ℝ) ^ (x - 1) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzh_le (by positivity))
        (Real.rpow_nonneg hn_pos.le _)
    have herr_le : q ^ n * (n : ℝ) ^ (x - 2) ≤ q ^ n * (n : ℝ) ^ (x - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
    have hmom_norm : ‖rootFreeOmegaMoment F (x : ℂ) n‖ ≤ (M + C₁) * q ^ n * (n : ℝ) ^ (x - 1) :=
      ((norm_le_norm_sub_add _ _).trans
        (add_le_add ((herr.trans_eq (mul_assoc _ _ _)).trans
          (mul_le_mul_of_nonneg_left herr_le hC₁_pos.le)) hlead_norm)).trans_eq (by ring)
    have hsum_cast : rootFreeOmegaMoment F (x : ℂ) n =
        ((∑ m ∈ Finset.range (n + 1), (rootFreeMonicOmegaCount F n m : ℝ) * x ^ m : ℝ) : ℂ) := by
      rw [rootFreeOmegaMoment_eq_sum_rootFreeMonicOmegaCount]; push_cast; rfl
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (n + 1), (rootFreeMonicOmegaCount F n m : ℝ) * x ^ m :=
      Finset.sum_nonneg fun m _ ↦ by positivity
    have hnorm_sum : ∑ m ∈ Finset.range (n + 1), (rootFreeMonicOmegaCount F n m : ℝ) * x ^ m =
        ‖rootFreeOmegaMoment F (x : ℂ) n‖ := by
      rw [hsum_cast, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    have hterm_le :
        (rootFreeMonicOmegaCount F n j : ℝ) * x ^ j ≤ (M + C₁) * q ^ n * (n : ℝ) ^ (x - 1) :=
      (Finset.single_le_sum (f := fun m : ℕ ↦ (rootFreeMonicOmegaCount F n m : ℝ) * x ^ m)
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr hj_lt)).trans
        (hnorm_sum.trans_le hmom_norm)
    calc (rootFreeMonicOmegaCount F n j : ℝ)
        = ((rootFreeMonicOmegaCount F n j : ℝ) * x ^ j) * (1 / x) ^ j := by
            rw [mul_assoc, ← mul_pow, mul_one_div_cancel hx_pos.ne', one_pow, mul_one]
      _ ≤ ((M + C₁) * q ^ n * (n : ℝ) ^ (x - 1)) * (1 / x) ^ j :=
          mul_le_mul_of_nonneg_right hterm_le (by positivity)

/-- Eventual (`Filter.atTop`) form of `exists_rootFreeMonicOmegaCount_le_of_pos`, uniform in
`η ∈ (0, q ^ 2 - q - δ]` and `j : ℕ` for any fixed `δ ∈ (0, 1)`. -/
theorem exists_eventually_rootFreeMonicOmegaCount_le (F : Type*) [Field F] [Finite F]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ η : ℝ, 0 < η → η ≤ (Nat.card F : ℝ) ^ 2 - (Nat.card F : ℝ) - δ →
        ∀ j : ℕ,
          (rootFreeMonicOmegaCount F n j : ℝ) ≤
            C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ ((Nat.card F : ℝ) + η - 1) *
              (1 / ((Nat.card F : ℝ) + η)) ^ j := by
  obtain ⟨C, hC_pos, hC⟩ := exists_rootFreeMonicOmegaCount_le_of_pos F hδ0 hδ1
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hC n hn

end PointwiseUpperBound

/-! ### 2. Head and Tail Root-Free Sums ($T_1, T_2$) and Tail Estimate -/

section HeadAndTailSums

/-- Head sum $T_1$ in the odd–even decomposition of `monicOmegaCount F n k`, summing over
`1 ≤ j ≤ k` with `j ≤ e * q * log (n - k)`. -/
noncomputable def headRootFreeSum (F : Type*) [Field F] [Finite F] (n k : ℕ) : ℕ :=
  ∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦
      (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ)),
    (k - j + Nat.card F - 1).choose (Nat.card F - 1) * rootFreeMonicOmegaCount F (n + j - k) j

/-- Definitional unfolding of `headRootFreeSum`. -/
theorem headRootFreeSum_def (F : Type*) [Field F] [Finite F] (n k : ℕ) :
    headRootFreeSum F n k =
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦
          (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ)),
        (k - j + Nat.card F - 1).choose (Nat.card F - 1) *
          rootFreeMonicOmegaCount F (n + j - k) j := by rfl

/-- Tail sum $T_2$ in the odd–even decomposition of `monicOmegaCount F n k`, summing over
`1 ≤ j ≤ k` with `e * q * log (n - k) < j`. -/
noncomputable def tailRootFreeSum (F : Type*) [Field F] [Finite F] (n k : ℕ) : ℕ :=
  ∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦
      Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ) < (j : ℝ)),
    (k - j + Nat.card F - 1).choose (Nat.card F - 1) * rootFreeMonicOmegaCount F (n + j - k) j

/-- Definitional unfolding of `tailRootFreeSum`. -/
theorem tailRootFreeSum_def (F : Type*) [Field F] [Finite F] (n k : ℕ) :
    tailRootFreeSum F n k =
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦
          Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ) < (j : ℝ)),
        (k - j + Nat.card F - 1).choose (Nat.card F - 1) *
          rootFreeMonicOmegaCount F (n + j - k) j := by rfl

@[simp, grind =]
theorem headRootFreeSum_zero_right {F : Type*} [Field F] [Finite F] (n : ℕ) :
    headRootFreeSum F n 0 = 0 := by rw [headRootFreeSum_def]; simp

@[simp, grind =]
theorem tailRootFreeSum_zero_right {F : Type*} [Field F] [Finite F] (n : ℕ) :
    tailRootFreeSum F n 0 = 0 := by rw [tailRootFreeSum_def]; simp

/-- Exact decomposition `monicOmegaCount F n k = headRootFreeSum F n k + tailRootFreeSum F n k`
($N(n, k) = T_1 + T_2$) for `1 ≤ k` and `(k : ℝ) ≤ (n : ℝ) / 2`. -/
theorem monicOmegaCount_eq_headRootFreeSum_add_tailRootFreeSum
    (F : Type*) [Field F] [Finite F] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : (k : ℝ) ≤ (n : ℝ) / 2) :
    monicOmegaCount F n k = headRootFreeSum F n k + tailRootFreeSum F n k := by
  rw [monicOmegaCount_eq_sum_rootFreeMonicOmegaCount F hk1 hkn, headRootFreeSum_def,
    tailRootFreeSum_def]
  have hnot : (Finset.Icc 1 k).filter (fun j : ℕ ↦
      Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ) < (j : ℝ)) =
      (Finset.Icc 1 k).filter (fun j : ℕ ↦
        ¬ (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ)) := by
    ext j; simp [not_le]
  rw [hnot, Finset.sum_filter_add_sum_filter_not]

private lemma choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b := by
  calc a.choose b
      ≤ a.choose b * b.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos b)
    _ = a.descFactorial b := (Nat.mul_comm _ _).trans
        (Nat.descFactorial_eq_factorial_mul_choose a b).symm
    _ ≤ a ^ b := Nat.descFactorial_le_pow a b

private lemma sum_exp_neg_filter_gt_le {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    (∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦ A < (j : ℝ)), Real.exp (-(j : ℝ))) ≤
      (1 - Real.exp (-1))⁻¹ * Real.exp (-A) := by
  set N₀ : ℕ := ⌊A⌋₊ + 1
  have hN₀_gt : A < (N₀ : ℝ) := by dsimp only [N₀]; push_cast; exact Nat.lt_floor_add_one A
  set S := (Finset.Icc 1 k).filter (fun j : ℕ ↦ A < (j : ℝ))
  let emb : ℕ ↪ ℕ := ⟨fun i ↦ N₀ + i, add_right_injective N₀⟩
  have hS_sub : S ⊆ (Finset.range (k + 1)).map emb := fun j hj ↦ by
    have hj_le : j ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    have hj_ge : N₀ ≤ j := Nat.succ_le_of_lt ((Nat.floor_lt hA).mpr (Finset.mem_filter.mp hj).2)
    rw [Finset.mem_map]
    exact ⟨j - N₀, Finset.mem_range.mpr (by omega), by dsimp [emb]; omega⟩
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hterm : ∀ i : ℕ, Real.exp (-((N₀ + i : ℕ) : ℝ)) =
      Real.exp (-(N₀ : ℝ)) * (Real.exp (-1)) ^ i := fun i ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  calc ∑ j ∈ S, Real.exp (-(j : ℝ))
      ≤ ∑ j ∈ (Finset.range (k + 1)).map emb, Real.exp (-(j : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ (Real.exp_pos _).le
    _ = Real.exp (-(N₀ : ℝ)) * ∑ i ∈ Finset.range (k + 1), (Real.exp (-1)) ^ i := by
        rw [Finset.sum_map]; dsimp only [emb, Function.Embedding.coeFn_mk]
        simp_rw [hterm, ← Finset.mul_sum]
    _ ≤ Real.exp (-(N₀ : ℝ)) * (1 - Real.exp (-1))⁻¹ := by
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _)
          (Real.exp_pos _).le
    _ ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-A) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))

/-- Uniform upper bound on the tail sum `tailRootFreeSum F n k` ($T_2$) when `2 < Nat.card F`,
`2 ≤ B`, and `(k : ℝ) ≤ (n : ℝ) / B`:
`tailRootFreeSum F n k ≤ C * q ^ (n - k) * (n - k) ^ (q - 2)`. -/
theorem exists_tailRootFreeSum_le (F : Type*) [Field F] [Finite F]
    (hq : 2 < Nat.card F) {B : ℝ} (hB : 2 ≤ B) :
    ∃ C > 0, ∀ n k : ℕ, (k : ℝ) ≤ (n : ℝ) / B →
      (tailRootFreeSum F n k : ℝ) ≤
        C * (Nat.card F : ℝ) ^ (n - k) * ((n - k : ℕ) : ℝ) ^ (Nat.card F - 2) := by
  have hq3_cast : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (show 3 ≤ Nat.card F from hq)
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_rootFreeMonicOmegaCount_le_of_pos F (δ := 3 / 5) (by norm_num) (by norm_num)
  set η : ℝ := (Real.exp 1 - 1) * q
  have hη0 : 0 < η := mul_pos (by linarith [Real.exp_one_gt_d9]) hq_pos
  have hη_le : η ≤ q ^ 2 - q - 3 / 5 := by dsimp only [η]; nlinarith [Real.exp_one_lt_d9]
  have hqη : q + η = Real.exp 1 * q := by dsimp only [η]; ring
  have hexp_q_sub_one_pos : 0 < Real.exp 1 * q - 1 := by nlinarith [Real.exp_one_gt_d9]
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set C : ℝ :=
    C₁ * ((Nat.card F + 1 : ℝ) ^ (Nat.card F - 1) *
      (2 : ℝ) ^ (Real.exp 1 * q - 1) * (1 - Real.exp (-1))⁻¹)
  have hC_pos : 0 < C := by
    dsimp only [C]; have : 0 < 1 - Real.exp (-1) := sub_pos.mpr hr1; positivity
  refine ⟨C, hC_pos, fun n k hknB ↦ ?_⟩
  have hk2 : (k : ℝ) ≤ (n : ℝ) / 2 :=
    hknB.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) zero_lt_two hB)
  have h2k : 2 * k ≤ n := Nat.cast_le.mp (by push_cast; linarith : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ))
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain rfl : k = 0 := by omega
    rw [tailRootFreeSum_zero_right, Nat.cast_zero]
    positivity
  · set m : ℕ := n - k
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    set A : ℝ := Real.exp 1 * q * Real.log (m : ℝ)
    have hA_nonneg : 0 ≤ A :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hm1))
    rw [tailRootFreeSum_def, Nat.cast_sum]
    set P : ℝ := C₁ * (Nat.card F + 1 : ℝ) ^ (Nat.card F - 1) *
      (2 : ℝ) ^ (Real.exp 1 * q - 1) * q ^ m * (m : ℝ) ^ (Nat.card F - 2) *
      (m : ℝ) ^ (Real.exp 1 * q)
    have hterm_bound : ∀ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦ A < (j : ℝ)),
        (((k - j + Nat.card F - 1).choose (Nat.card F - 1) *
            rootFreeMonicOmegaCount F (n + j - k) j : ℕ) : ℝ) ≤ P * Real.exp (-(j : ℝ)) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hshift : n + j - k = m + j := by omega
      have hbinom_nat : (k - j + Nat.card F - 1).choose (Nat.card F - 1) ≤
          ((Nat.card F + 1) * m) ^ (Nat.card F - 1) := by
        refine (choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
        calc k - j + Nat.card F - 1
            ≤ m + Nat.card F * 1 := by omega
          _ ≤ m + Nat.card F * m := Nat.add_le_add_left (Nat.mul_le_mul_left _ hm1) m
          _ = (Nat.card F + 1) * m := by ring
      have hbinom : ((k - j + Nat.card F - 1).choose (Nat.card F - 1) : ℝ) ≤
          (Nat.card F + 1 : ℝ) ^ (Nat.card F - 1) * (m : ℝ) ^ (Nat.card F - 1) := by
        exact (Nat.cast_le.mpr hbinom_nat).trans_eq (by push_cast; rw [mul_pow])
      have hrf := hC₁ (m + j) (by omega) η hη0 hη_le j
      rw [hqη] at hrf
      have hmj_rpow : ((m + j : ℕ) : ℝ) ^ (Real.exp 1 * q - 1) ≤
          (2 : ℝ) ^ (Real.exp 1 * q - 1) * (m : ℝ) ^ (Real.exp 1 * q - 1) := by
        have hle2m : ((m + j : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
          exact_mod_cast (by omega : m + j ≤ 2 * m)
        exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle2m hexp_q_sub_one_pos.le).trans_eq
          (Real.mul_rpow zero_le_two hm_pos.le)
      have hq_cancel : q ^ (m + j) * (1 / (Real.exp 1 * q)) ^ j =
          q ^ m * Real.exp (-(j : ℝ)) := by
        have hexp_j : Real.exp (-(j : ℝ)) = (1 / Real.exp 1) ^ j := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
        have h1q : q ^ j * (1 / q) ^ j = 1 := by
          rw [← mul_pow, mul_one_div_cancel hq_pos.ne', one_pow]
        rw [hexp_j, pow_add, show 1 / (Real.exp 1 * q) = (1 / Real.exp 1) * (1 / q) by ring,
          mul_pow, mul_assoc (q ^ m), mul_left_comm (q ^ j), h1q, mul_one]
      have hm_comb : (m : ℝ) ^ (Nat.card F - 1) * (m : ℝ) ^ (Real.exp 1 * q - 1) =
          (m : ℝ) ^ (Nat.card F - 2) * (m : ℝ) ^ (Real.exp 1 * q) := by
        rw [show (Nat.card F - 1 : ℕ) = (Nat.card F - 2) + 1 by omega, pow_succ, mul_assoc,
          ← Real.rpow_one_add' hm_pos.le (by linarith)]
        congr 2; ring
      rw [Nat.cast_mul, hshift]
      calc ((k - j + Nat.card F - 1).choose (Nat.card F - 1) : ℝ) *
            (rootFreeMonicOmegaCount F (m + j) j : ℝ)
          ≤ ((Nat.card F + 1 : ℝ) ^ (Nat.card F - 1) * (m : ℝ) ^ (Nat.card F - 1)) *
              (C₁ * q ^ (m + j) * ((m + j : ℕ) : ℝ) ^ (Real.exp 1 * q - 1) *
                (1 / (Real.exp 1 * q)) ^ j) :=
            mul_le_mul hbinom hrf (Nat.cast_nonneg _) (by positivity)
        _ = C₁ * (Nat.card F + 1 : ℝ) ^ (Nat.card F - 1) * (m : ℝ) ^ (Nat.card F - 1) *
              ((m + j : ℕ) : ℝ) ^ (Real.exp 1 * q - 1) *
              (q ^ m * Real.exp (-(j : ℝ))) := by rw [← hq_cancel]; ring
        _ ≤ C₁ * (Nat.card F + 1 : ℝ) ^ (Nat.card F - 1) * (m : ℝ) ^ (Nat.card F - 1) *
              ((2 : ℝ) ^ (Real.exp 1 * q - 1) * (m : ℝ) ^ (Real.exp 1 * q - 1)) *
              (q ^ m * Real.exp (-(j : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmj_rpow (by positivity)) (by positivity)
        _ = P * Real.exp (-(j : ℝ)) := by
            dsimp only [P]
            linear_combination C₁ * (Nat.card F + 1 : ℝ) ^ (Nat.card F - 1) *
              (2 : ℝ) ^ (Real.exp 1 * q - 1) * q ^ m * Real.exp (-(j : ℝ)) * hm_comb
    have hexpA : (m : ℝ) ^ (Real.exp 1 * q) * Real.exp (-A) = 1 := by
      dsimp only [A]
      rw [Real.rpow_def_of_pos hm_pos, ← Real.exp_add,
        show Real.log (m : ℝ) * (Real.exp 1 * q) + -(Real.exp 1 * q * Real.log (m : ℝ)) = 0 by ring,
        Real.exp_zero]
    calc (∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦ A < (j : ℝ)),
          (((k - j + Nat.card F - 1).choose (Nat.card F - 1) *
            rootFreeMonicOmegaCount F (n + j - k) j : ℕ) : ℝ))
        ≤ P * ∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦ A < (j : ℝ)), Real.exp (-(j : ℝ)) :=
          (Finset.sum_le_sum hterm_bound).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ P * ((1 - Real.exp (-1))⁻¹ * Real.exp (-A)) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_filter_gt_le hA_nonneg k)
            (by dsimp [P]; positivity)
      _ = C * q ^ m * (m : ℝ) ^ (Nat.card F - 2) *
            ((m : ℝ) ^ (Real.exp 1 * q) * Real.exp (-A)) := by dsimp only [C, P]; ring
      _ = C * q ^ m * (m : ℝ) ^ (Nat.card F - 2) := by rw [hexpA, mul_one]

end HeadAndTailSums

/-! ### 3. Auxiliary Polynomial `polyQ` ($Q_j(X)$) and Derivative APIs -/

section PolyQ

/-- Auxiliary polynomial
$Q_j(X) = \sum_{m = 0}^{j - 1} \frac{\mathrm{Re}(h^{(m)}(0))}{m! (j - 1 - m)!} X^{j - 1 - m}$
governing the main term of `rootFreeMonicOmegaCount`. -/
noncomputable def polyQ (F : Type*) [Semiring F] (j : ℕ) (X : ℝ) : ℝ :=
  ∑ m ∈ Finset.range j,
    (iteratedDeriv m (rootFreeEulerH F) 0).re /
      ((m.factorial : ℝ) * ((j - 1 - m).factorial : ℝ)) * X ^ (j - 1 - m)

/-- Definitional unfolding of `polyQ`. -/
theorem polyQ_def (F : Type*) [Semiring F] (j : ℕ) (X : ℝ) :
    polyQ F j X =
      ∑ m ∈ Finset.range j,
        (iteratedDeriv m (rootFreeEulerH F) 0).re /
          ((m.factorial : ℝ) * ((j - 1 - m).factorial : ℝ)) * X ^ (j - 1 - m) := by rfl

section SemiringPolyQ

variable {F : Type*} [Semiring F]

@[simp, grind =]
theorem polyQ_zero (X : ℝ) : polyQ F 0 X = 0 := by
  rw [polyQ_def, Finset.range_zero, Finset.sum_empty]

@[simp, grind =]
theorem polyQ_one (X : ℝ) : polyQ F 1 X = 1 := by
  rw [polyQ_def, Finset.range_one, Finset.sum_singleton]
  simp [rootFreeEulerH_zero]

/-- Antidiagonal representation
$Q_j(X) = \sum_{m + \ell = j - 1} \frac{\mathrm{Re}(h^{(m)}(0))}{m! \ell!} X^\ell$ for `1 ≤ j`. -/
theorem polyQ_eq_sum_antidiagonal {j : ℕ} (hj : 1 ≤ j) (X : ℝ) :
    polyQ F j X =
      ∑ ml ∈ Finset.antidiagonal (j - 1),
        (iteratedDeriv ml.1 (rootFreeEulerH F) 0).re /
          ((ml.1.factorial : ℝ) * (ml.2.factorial : ℝ)) * X ^ ml.2 := by
  have hj_range : Finset.range j = Finset.range ((j - 1) + 1) :=
    congrArg Finset.range (Nat.sub_add_cancel hj).symm
  rw [polyQ_def, hj_range]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m l ↦ (iteratedDeriv m (rootFreeEulerH F) 0).re /
      ((m.factorial : ℝ) * (l.factorial : ℝ)) * X ^ l) (j - 1)).symm

/-- Exact `HasDerivAt` formula for `polyQ F j` at any `X : ℝ` and for every `j : ℕ`. -/
theorem hasDerivAt_polyQ (j : ℕ) (X : ℝ) :
    HasDerivAt (polyQ F j)
      (∑ m ∈ Finset.range (j - 1),
        (iteratedDeriv m (rootFreeEulerH F) 0).re /
          ((m.factorial : ℝ) * ((j - 2 - m).factorial : ℝ)) * X ^ (j - 2 - m))
      X := by
  rcases j with _ | _ | j'
  · simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty]
    exact (hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ polyQ_zero y)
  · simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
    exact (hasDerivAt_const X (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ polyQ_one y)
  · change HasDerivAt (polyQ F (j' + 2))
        (∑ m ∈ Finset.range (j' + 1),
          (iteratedDeriv m (rootFreeEulerH F) 0).re /
            ((m.factorial : ℝ) * ((j' - m).factorial : ℝ)) * X ^ (j' - m)) X
    have hfun : polyQ F (j' + 2) = fun y ↦
        (∑ m ∈ Finset.range (j' + 1),
          (iteratedDeriv m (rootFreeEulerH F) 0).re /
            ((m.factorial : ℝ) * ((j' + 1 - m).factorial : ℝ)) * y ^ (j' + 1 - m)) +
          (iteratedDeriv (j' + 1) (rootFreeEulerH F) 0).re /
            (((j' + 1).factorial : ℝ) * 1) := by
      ext y; rw [polyQ_def, Finset.sum_range_succ]; simp
    rw [hfun]
    refine (HasDerivAt.fun_sum fun m hm ↦ ?_).add_const _
    have hm_lt : m < j' + 1 := Finset.mem_range.mp hm
    have hexp : j' + 1 - m = (j' - m) + 1 := by omega
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (j' + 1 - m))
        (((j' - m + 1 : ℕ) : ℝ) * X ^ (j' - m)) X := by
      rw [hexp]; simpa using hasDerivAt_pow (j' - m + 1) X
    refine (hpow.const_mul
      ((iteratedDeriv m (rootFreeEulerH F) 0).re /
        ((m.factorial : ℝ) * ((j' + 1 - m).factorial : ℝ)))).congr_deriv ?_
    rw [hexp, Nat.factorial_succ]
    have hsucc_ne : ((j' - m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hjm_fac : ((j' - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (j' - m).factorial_ne_zero
    push_cast
    field_simp [hsucc_ne, hm_fac, hjm_fac]

variable (F) in
/-- Real differentiability of `polyQ F j` on all of `ℝ`. -/
theorem differentiable_polyQ (j : ℕ) : Differentiable ℝ (polyQ F j) :=
  fun X ↦ (hasDerivAt_polyQ j X).differentiableAt

/-- Explicit formula for `deriv (polyQ F j) X` valid for all `j : ℕ` and `X : ℝ`. -/
theorem deriv_polyQ (j : ℕ) (X : ℝ) :
    deriv (polyQ F j) X =
      ∑ m ∈ Finset.range (j - 1),
        (iteratedDeriv m (rootFreeEulerH F) 0).re /
          ((m.factorial : ℝ) * ((j - 2 - m).factorial : ℝ)) * X ^ (j - 2 - m) :=
  (hasDerivAt_polyQ j X).deriv

@[simp]
theorem deriv_polyQ_zero (X : ℝ) : deriv (polyQ F 0) X = 0 := by rw [deriv_polyQ]; simp

@[simp]
theorem deriv_polyQ_one (X : ℝ) : deriv (polyQ F 1) X = 0 := by rw [deriv_polyQ]; simp

end SemiringPolyQ

/-- Over a finite field `F`, coercing `polyQ F j X` to `ℂ` replaces `.re` on each Maclaurin
derivative `iteratedDeriv m (rootFreeEulerH F) 0` by the complex derivative itself. -/
theorem ofReal_polyQ {F : Type*} [Field F] [Finite F] (j : ℕ) (X : ℝ) :
    (polyQ F j X : ℂ) =
      ∑ m ∈ Finset.range j,
        iteratedDeriv m (rootFreeEulerH F) 0 /
          ((m.factorial : ℂ) * ((j - 1 - m).factorial : ℂ)) * (X : ℂ) ^ (j - 1 - m) := by
  rw [polyQ_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  rw [ofReal_re_iteratedDeriv_rootFreeEulerH_zero]

end PolyQ

/-! ### 4. Uniform Saddle-Point Estimate for $N'(n, j)$ when $j \le e q \log n$ -/

section UniformRootFreeEstimate

private lemma iteratedDeriv_cexp_const_mul_zero (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ Complex.exp (c * z)) 0 = c ^ k := by
  have hfun : ∀ m : ℕ,
      iteratedDeriv m (fun z : ℂ ↦ Complex.exp (c * z)) =
        fun z : ℂ ↦ c ^ m * Complex.exp (c * z) := by
    intro m
    induction m with
    | zero => ext z; simp
    | succ m ih =>
      ext z; rw [iteratedDeriv_succ, ih]
      have hd1 : HasDerivAt (fun w : ℂ ↦ c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
      exact ((hd1.cexp.const_mul (c ^ m)).congr_deriv (by rw [pow_succ]; ring)).deriv
  rw [hfun k]; simp

private lemma two_pi_I_inv_mul_circleIntegral_rootFreeMainTerm
    {F : Type*} [Field F] [Finite F] {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) {r : ℝ}
    (hr0 : 0 < r) (hrq : r < (Nat.card F : ℝ) ^ 2) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, r),
          (z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)) /
            z ^ (j + 1)) =
      (((Nat.card F : ℝ) ^ n / (n : ℝ) * polyQ F j (Real.log (n : ℝ)) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_sq_pos : (0 : ℝ) < (Nat.card F : ℝ) ^ 2 := by positivity
  set c : ℂ := (Real.log (n : ℝ) : ℂ)
  have hcpow_sub : ∀ z : ℂ, (n : ℂ) ^ (z - 1) = Complex.exp (c * z) / (n : ℂ) := fun z ↦ by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le]
    dsimp only [c]; rw [mul_sub, mul_one, Complex.exp_sub]; congr 1
    rw [Complex.ofReal_log hn_pos.le, Complex.ofReal_natCast, Complex.exp_log hn_ne]
  let g : ℂ → ℂ := fun z ↦ rootFreeEulerH F z * Complex.exp (c * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 r) :=
    ((differentiableOn_rootFreeEulerH F).mono (Metric.closedBall_subset_ball hrq)).mul
      (((differentiable_id.const_mul c).cexp).differentiableOn)
  have hcongr : (∮ z in C(0, r),
      (z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)) / z ^ (j + 1)) =
      ((Nat.card F : ℂ) ^ n / (n : ℂ)) •
        ∮ z in C(0, r), (1 / (z - 0) ^ ((j - 1) + 1)) • g z := by
    rw [← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := fun h0 ↦ hr0.ne (by simpa [h0] using hz)
    rw [hcpow_sub z, show j + 1 = 1 + ((j - 1) + 1) by omega, pow_add, pow_one, sub_zero]
    dsimp only [g]; simp only [smul_eq_mul]; field_simp [hz_ne, hn_ne]
  have hcauchy := hg_diff.circleIntegral_one_div_sub_center_pow_smul hr0 (j - 1)
  have hh_cd : ContDiffAt ℂ (j - 1) (rootFreeEulerH F) 0 :=
    (analyticOnNhd_rootFreeEulerH F 0 (Metric.mem_ball_self hq_sq_pos)).contDiffAt
  have hexp_cd : ContDiffAt ℂ (j - 1) (fun z : ℂ ↦ Complex.exp (c * z)) 0 := by fun_prop
  have hleib : iteratedDeriv (j - 1) g 0 / ((j - 1).factorial : ℂ) =
      (polyQ F j (Real.log (n : ℝ)) : ℂ) := by
    have hmul := iteratedDeriv_fun_mul (n := j - 1) (x := (0 : ℂ)) hh_cd hexp_cd
    change iteratedDeriv (j - 1) g 0 = _ at hmul
    rw [hmul, show (j - 1) + 1 = j by omega, Finset.sum_div, ofReal_polyQ]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j - 1 := by have := Finset.mem_range.mp hm; omega
    rw [iteratedDeriv_cexp_const_mul_zero]
    have hchoose : (((j - 1).choose m : ℂ) * (m.factorial : ℂ) * ((j - 1 - m).factorial : ℂ)) =
        ((j - 1).factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hjm_ne : ((j - 1 - m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (j - 1 - m).factorial_ne_zero
    have hj1_ne : ((j - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j - 1).factorial_ne_zero
    dsimp only [c]; field_simp [hm_ne, hjm_ne, hj1_ne]
    linear_combination iteratedDeriv m (rootFreeEulerH F) 0 *
      (Real.log (n : ℝ) : ℂ) ^ (j - 1 - m) * hchoose
  rw [hcongr, hcauchy, smul_eq_mul, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcancel : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (((Nat.card F : ℂ) ^ n / (n : ℂ)) *
        ((2 * (Real.pi : ℂ) * Complex.I / ((j - 1).factorial : ℂ)) *
          iteratedDeriv (j - 1) g 0)) =
      ((Nat.card F : ℂ) ^ n / (n : ℂ)) *
        (iteratedDeriv (j - 1) g 0 / ((j - 1).factorial : ℂ)) := by field_simp [hpi, hI]
  rw [hcancel, hleib]; push_cast; rfl

private lemma exp_div_pow_mul_sqrt_le_div_factorial {j : ℕ} (hj : 1 ≤ j) :
    Real.exp (j : ℝ) / ((j : ℝ) ^ j * Real.sqrt (j : ℝ)) ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)) / (j.factorial : ℝ) := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := zero_lt_one.trans_le hj1
  have hst := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hj_pos).le
  have hgam : Real.Gamma (j : ℝ) = ((j - 1).factorial : ℝ) := by
    conv_lhs => rw [show (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hj]; simp]
    exact Real.Gamma_nat_eq_factorial (j - 1)
  rw [hgam] at hst
  have hexp_tw : Real.exp (1 / (12 * (j : ℝ))) ≤ Real.exp (1 / 12) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfac : (j : ℝ) * ((j - 1).factorial : ℝ) = (j.factorial : ℝ) := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub hj]; ring
  have hrpow : (j : ℝ) * (j : ℝ) ^ ((j : ℝ) - 1 / 2) = (j : ℝ) ^ j * Real.sqrt (j : ℝ) := by
    calc (j : ℝ) * (j : ℝ) ^ ((j : ℝ) - 1 / 2)
        = (j : ℝ) ^ (1 : ℝ) * (j : ℝ) ^ ((j : ℝ) - 1 / 2) := by rw [Real.rpow_one]
      _ = (j : ℝ) ^ ((j : ℝ) + 1 / 2) := by rw [← Real.rpow_add hj_pos]; ring_nf
      _ = (j : ℝ) ^ j * Real.sqrt (j : ℝ) := by
          rw [Real.rpow_add hj_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr j.factorial_pos)]
  calc Real.exp (j : ℝ) * (j.factorial : ℝ)
      = Real.exp (j : ℝ) * ((j : ℝ) * ((j - 1).factorial : ℝ)) := by rw [← hfac]
    _ ≤ Real.exp (j : ℝ) * ((j : ℝ) * (Real.sqrt (2 * Real.pi) *
          (j : ℝ) ^ ((j : ℝ) - 1 / 2) * Real.exp (-(j : ℝ)) * Real.exp (1 / 12))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hst.trans (mul_le_mul_of_nonneg_left hexp_tw (by positivity))) hj_pos.le)
          (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)) *
          ((j : ℝ) * (j : ℝ) ^ ((j : ℝ) - 1 / 2)) *
          (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) := by ring
    _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) * ((j : ℝ) ^ j * Real.sqrt (j : ℝ)) := by
        rw [hrpow, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Uniform saddle-point estimate for `rootFreeMonicOmegaCount F n j` ($N'(n, j)$) when
`2 < Nat.card F`, `1 ≤ n`, and `j ≤ e * q * log n`. -/
theorem exists_rootFreeMonicOmegaCount_sub_polyQ_le (F : Type*) [Field F] [Finite F]
    (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ j : ℕ, (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * Real.log (n : ℝ) →
        |(rootFreeMonicOmegaCount F n j : ℝ) -
            (Nat.card F : ℝ) ^ n / (n : ℝ) * polyQ F j (Real.log (n : ℝ))| ≤
          C * ((Nat.card F : ℝ) ^ n / (n : ℝ)) *
            (Real.log (n : ℝ) ^ j / ((j.factorial : ℝ) * (n : ℝ))) := by
  have hq3_cast : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (show 3 ≤ Nat.card F from hq)
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := by linarith
  have heq_lt_sq : Real.exp 1 * q < q ^ 2 := by nlinarith [Real.exp_one_lt_d9]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_norm_rootFreeOmegaMoment_sub_le (F := F) (r := Real.exp 1 * q) heq_lt_sq
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_circleArcIntegral_norm_cpow_sub_le
  set C : ℝ := (2 * Real.pi)⁻¹ * (C₁ * C₂ * (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)))
  refine ⟨C, by dsimp [C]; positivity, fun n hn j hj_bound ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [rootFreeMonicOmegaCount_eq_zero_of_pos_of_zero hn, polyQ_zero, Nat.cast_zero, mul_zero,
      sub_zero, abs_zero]
    positivity
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · exfalso
      simp only [Nat.cast_one, Real.log_one, mul_zero] at hj_bound
      linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1]
    · have hn1_lt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1_lt
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1_lt
      set r : ℝ := (j : ℝ) / Real.log (n : ℝ)
      have hj_pos_r : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hr0 : 0 < r := div_pos hj_pos_r hlog_pos
      have hrlog : r * Real.log (n : ℝ) = (j : ℝ) := div_mul_cancel₀ (j : ℝ) hlog_pos.ne'
      have hr_le : r ≤ Real.exp 1 * q := (div_le_iff₀ hlog_pos).mpr hj_bound
      have hrq : r < q ^ 2 := hr_le.trans_lt heq_lt_sq
      have hc1 := two_pi_I_inv_mul_circleIntegral_rootFreeOmegaMoment (F := F) hr0 n j
      have hc2 := two_pi_I_inv_mul_circleIntegral_rootFreeMainTerm (F := F) hn hj1 hr0 hrq
      let f₁ : ℂ → ℂ := fun z ↦ rootFreeOmegaMoment F z n / z ^ (j + 1)
      let f₂ : ℂ → ℂ := fun z ↦
        (z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)) / z ^ (j + 1)
      have hz_pow_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ^ (j + 1) ≠ 0 := fun z hz ↦
        pow_ne_zero _ fun h0 ↦ hr0.ne (by simpa [h0] using hz)
      have hf₁_cont : ContinuousOn f₁ (Metric.sphere 0 r) :=
        ((differentiable_rootFreeOmegaMoment F n).continuous.continuousOn).div
          (by fun_prop) hz_pow_ne
      have hf₂_cont : ContinuousOn f₂ (Metric.sphere 0 r) := by
        refine ContinuousOn.div ?_ (by fun_prop) hz_pow_ne
        have hh_cont : ContinuousOn (rootFreeEulerH F) (Metric.sphere 0 r) :=
          (differentiableOn_rootFreeEulerH F).continuousOn.mono
            (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hrq))
        have hcpow_cont : ContinuousOn (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) (Metric.sphere 0 r) :=
          Continuous.continuousOn <| by
            have heq : (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) =
                fun z : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * (z - 1)) := by
              ext z; exact Complex.cpow_def_of_ne_zero hn_ne (z - 1)
            rw [heq]; fun_prop
        exact ((continuousOn_id.mul hh_cont).mul continuousOn_const).mul hcpow_cont
      have habs_eq : |(rootFreeMonicOmegaCount F n j : ℝ) -
          q ^ n / (n : ℝ) * polyQ F j (Real.log (n : ℝ))| =
          (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (f₁ z - f₂ z)‖ := by
        have hdiff_c : (((rootFreeMonicOmegaCount F n j : ℝ) -
            q ^ n / (n : ℝ) * polyQ F j (Real.log (n : ℝ)) : ℝ) : ℂ) =
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), (f₁ z - f₂ z) := by
          rw [Complex.ofReal_sub, Complex.ofReal_natCast, ← hc1, ← hc2, ← mul_sub,
            circleIntegral.integral_sub (hf₁_cont.circleIntegrable hr0.le)
              (hf₂_cont.circleIntegrable hr0.le)]
        have h := congrArg norm hdiff_c
        rwa [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at h
      have harc_step := norm_circleIntegral_zero_le_arcIntegral hr0 (hf₁_cont.sub hf₂_cont)
      set K₀ : ℝ := C₁ * q ^ n * Real.exp (j : ℝ) / ((n : ℝ) ^ 2 * r ^ (j + 1))
      have hpt : ∀ θ : ℝ,
          ‖(f₁ - f₂) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
            K₀ * ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖ := by
        intro θ
        set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
        have hz_norm : ‖z‖ = r := by
          dsimp only [z]
          rw [norm_mul, Complex.norm_of_nonneg hr0.le, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have herr := hC₁ n hn z (hz_norm.trans_le hr_le)
        have hnr : (n : ℝ) ^ r = Real.exp (j : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm, hrlog]
        have hrpow_split : (n : ℝ) ^ (z.re - 2) =
            (Real.exp (j : ℝ) / (n : ℝ) ^ 2) * ‖(n : ℂ) ^ (z - (r : ℂ))‖ := by
          calc (n : ℝ) ^ (z.re - 2)
              = (n : ℝ) ^ ((r - 2) + (z.re - r)) := by congr 1; ring
            _ = (n : ℝ) ^ (r - 2) * (n : ℝ) ^ (z.re - r) := Real.rpow_add hn_pos _ _
            _ = (Real.exp (j : ℝ) / (n : ℝ) ^ 2) * ‖(n : ℂ) ^ (z - (r : ℂ))‖ := by
                rw [Real.rpow_sub hn_pos, Real.rpow_two, hnr, ← Complex.ofReal_natCast,
                  Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.sub_re, Complex.ofReal_re]
        dsimp only [Pi.sub_apply, f₁, f₂]
        rw [← sub_div, norm_div, norm_pow, hz_norm]
        exact (div_le_div_of_nonneg_right herr (by positivity)).trans_eq
          (by rw [hrpow_split]; dsimp only [K₀]; ring)
      let γ : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * θ)
      have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
      have hcont_lhs : Continuous (fun θ : ℝ ↦ ‖(f₁ - f₂) (γ θ)‖) :=
        ((hf₁_cont.sub hf₂_cont).comp_continuous hγ_cont fun θ ↦ by
          dsimp only [γ]
          rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_of_nonneg hr0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]).norm
      have hcont_rhs : Continuous (fun θ : ℝ ↦ K₀ * ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖) := by
        have heq : (fun θ : ℝ ↦ K₀ * ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖) =
            fun θ : ℝ ↦ K₀ * (n : ℝ) ^ ((γ θ - (r : ℂ)).re) := by
          ext θ
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        rw [heq]
        exact continuous_const.mul (continuous_const.rpow
          (Complex.continuous_re.comp (hγ_cont.sub continuous_const)) fun _ ↦ Or.inl hn_pos.ne')
      have hint_mono :
          (∫ θ in -Real.pi..Real.pi, ‖(f₁ - f₂) (γ θ)‖) ≤
            K₀ * ∫ θ in -Real.pi..Real.pi, ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun θ _ ↦ hpt θ
      have harc_bound := hC₂ n hn2 r hr0
      rw [hrlog] at harc_bound
      have halg_K : K₀ * (C₂ * (r / Real.sqrt (j : ℝ))) =
          C₁ * C₂ * (q ^ n / (n : ℝ)) * (Real.log (n : ℝ) ^ j / (n : ℝ)) *
            (Real.exp (j : ℝ) / ((j : ℝ) ^ j * Real.sqrt (j : ℝ))) := by
        have hr_pow : r ^ j = (j : ℝ) ^ j / Real.log (n : ℝ) ^ j := by dsimp [r]; rw [div_pow]
        have hsqrt_ne : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hj_pos_r).ne'
        dsimp only [K₀]
        rw [pow_succ r j, hr_pow]
        field_simp [hn_pos.ne', hr0.ne', hj_pos_r.ne', hlog_pos.ne', hsqrt_ne]
      rw [habs_eq]
      calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (f₁ z - f₂ z)‖
          ≤ (2 * Real.pi)⁻¹ * (r * ∫ θ in -Real.pi..Real.pi, ‖(f₁ - f₂) (γ θ)‖) :=
            mul_le_mul_of_nonneg_left harc_step (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ * (K₀ * (r * ∫ θ in -Real.pi..Real.pi, ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖)) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hint_mono hr0.le).trans_eq (by ring)) (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ * (K₀ * (C₂ * (r / Real.sqrt (j : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left harc_bound (by dsimp [K₀]; positivity)) (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ *
              (C₁ * C₂ * (q ^ n / (n : ℝ)) * (Real.log (n : ℝ) ^ j / (n : ℝ)) *
                ((Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)) / (j.factorial : ℝ))) := by
            rw [halg_K]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (exp_div_pow_mul_sqrt_le_div_factorial hj1)
                (by positivity)) (by positivity)
        _ = C * (q ^ n / (n : ℝ)) * (Real.log (n : ℝ) ^ j / ((j.factorial : ℝ) * (n : ℝ))) := by
            dsimp only [C]; ring

/-- Eventual (`Filter.atTop`) form of `exists_rootFreeMonicOmegaCount_sub_polyQ_le` when
`2 < Nat.card F` and `j ≤ e * q * log n`. -/
theorem exists_eventually_rootFreeMonicOmegaCount_sub_polyQ_le (F : Type*) [Field F] [Finite F]
    (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ j : ℕ, (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * Real.log (n : ℝ) →
        |(rootFreeMonicOmegaCount F n j : ℝ) -
            (Nat.card F : ℝ) ^ n / (n : ℝ) * polyQ F j (Real.log (n : ℝ))| ≤
          C * ((Nat.card F : ℝ) ^ n / (n : ℝ)) *
            (Real.log (n : ℝ) ^ j / ((j.factorial : ℝ) * (n : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_rootFreeMonicOmegaCount_sub_polyQ_le F hq
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hC n hn

end UniformRootFreeEstimate

/-! ### 5. Cauchy Bounds on $h^{(m)}(0) / m!$, $Q_j(X)$, and $Q_j'(X)$ -/

section PolyQBounds

private lemma exists_norm_iteratedDeriv_zero_div_factorial_le_of_diff {R : ℝ} (hR_pos : 0 < R)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 R)) :
    ∃ C > 0, ∀ m : ℕ, ‖iteratedDeriv m g 0 / (m.factorial : ℂ)‖ ≤ C * (1 / R) ^ m := by
  have hg_sphere_cont : ContinuousOn (fun z : ℂ ↦ ‖g z‖) (Metric.sphere 0 R) :=
    (hg_diff.continuousOn.mono Metric.sphere_subset_closedBall).norm
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hR_pos.le) hg_sphere_cont
  set C : ℝ := max ‖g z₀‖ 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun m ↦ ?_⟩
  have hcauchy := hg_diff.circleIntegral_one_div_sub_center_pow_smul hR_pos m
  have hformula : iteratedDeriv m g 0 / (m.factorial : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), g z / z ^ (m + 1) := by
    have hcongr : (∮ z in C(0, R), g z / z ^ (m + 1)) =
        ∮ z in C(0, R), (1 / (z - 0) ^ (m + 1)) • g z :=
      circleIntegral.integral_congr hR_pos.le fun z _ ↦ by
        simp only [sub_zero, smul_eq_mul, one_div]; exact div_eq_inv_mul _ _
    rw [hcongr, hcauchy, smul_eq_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero]
  have hint_norm : ‖∮ z in C(0, R), g z / z ^ (m + 1)‖ ≤ 2 * Real.pi * R * (C / R ^ (m + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le fun z hz ↦ ?_
    have hz_norm : ‖z‖ = R := by simpa using hz
    rw [norm_div, norm_pow, hz_norm]
    exact div_le_div_of_nonneg_right ((hz₀_max hz).trans (le_max_left _ _)) (by positivity)
  rw [hformula, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R), g z / z ^ (m + 1)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (C / R ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = C * (1 / R) ^ m := by
        rw [pow_succ, one_div, inv_pow]; field_simp [Real.pi_ne_zero, hR_pos.ne']

/-- Cauchy derivative bound `‖iteratedDeriv m (rootFreeEulerH F) 0 / m!‖ ≤ C * (1 / (2.9 * q)) ^ m`
valid for all `m : ℕ` whenever `2 < Nat.card F`. -/
theorem exists_norm_iteratedDeriv_rootFreeEulerH_div_factorial_le
    (F : Type*) [Field F] [Finite F] (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ m : ℕ,
      ‖iteratedDeriv m (rootFreeEulerH F) 0 / (m.factorial : ℂ)‖ ≤
        C * (1 / ((2.9 : ℝ) * (Nat.card F : ℝ))) ^ m := by
  have hq3_cast : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (show 3 ≤ Nat.card F from hq)
  set R : ℝ := (2.9 : ℝ) * (Nat.card F : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_lt : R < (Nat.card F : ℝ) ^ 2 := by dsimp [R]; nlinarith
  exact exists_norm_iteratedDeriv_zero_div_factorial_le_of_diff hR_pos
    ((differentiableOn_rootFreeEulerH F).mono (Metric.closedBall_subset_ball hR_lt))

/-- Cauchy derivative bound `‖iteratedDeriv m (rootFreeEulerH F) 0 / m!‖ ≤ C * (1 / (2.9 * q)) ^ m`
for `1 ≤ m` whenever `2 < Nat.card F`. -/
theorem exists_norm_iteratedDeriv_rootFreeEulerH_le (F : Type*) [Field F] [Finite F]
    (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ‖iteratedDeriv m (rootFreeEulerH F) 0 / (m.factorial : ℂ)‖ ≤
        C * (1 / ((2.9 : ℝ) * (Nat.card F : ℝ))) ^ m := by
  have hq3_cast : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (show 3 ≤ Nat.card F from hq)
  set R : ℝ := (2.9 : ℝ) * (Nat.card F : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_lt : R < (Nat.card F : ℝ) ^ 2 := by dsimp [R]; nlinarith
  let g : ℂ → ℂ := fun z ↦ rootFreeEulerH F z - 1
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedDeriv_zero_div_factorial_le_of_diff hR_pos
    (((differentiableOn_rootFreeEulerH F).mono (Metric.closedBall_subset_ball hR_lt)).sub
      (differentiableOn_const 1))
  refine ⟨C, hC_pos, fun m hm ↦ ?_⟩
  have hderiv_g : deriv (rootFreeEulerH F) = deriv g :=
    _root_.funext fun w ↦ (deriv_sub_const (f := rootFreeEulerH F) 1).symm
  have hderiv_eq : iteratedDeriv m (rootFreeEulerH F) 0 = iteratedDeriv m g 0 := by
    rw [show m = (m - 1) + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ', hderiv_g]
  rw [hderiv_eq]
  exact hC m

private lemma factorial_le_pow_mul_factorial_sub {N m : ℕ} (hm : m ≤ N) :
    N.factorial ≤ N ^ m * (N - m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    calc N.factorial
        ≤ N ^ k * (N - k).factorial := ih (Nat.le_of_succ_le hm)
      _ = N ^ k * ((N - (k + 1) + 1) * (N - (k + 1)).factorial) := by
          rw [show N - k = (N - (k + 1)) + 1 by omega, Nat.factorial_succ]
      _ ≤ N ^ k * (N * (N - (k + 1)).factorial) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = N ^ (k + 1) * (N - (k + 1)).factorial := by rw [pow_succ]; ring

private lemma pow_div_factorial_sub_le {N m : ℕ} (hm : m ≤ N) {X A : ℝ}
    (hX : 0 ≤ X) (hNX : (N : ℝ) ≤ A * X) :
    X ^ (N - m) / ((N - m).factorial : ℝ) ≤ A ^ m * (X ^ N / (N.factorial : ℝ)) := by
  rw [← mul_div_assoc,
    div_le_div_iff₀ (Nat.cast_pos.mpr (N - m).factorial_pos) (Nat.cast_pos.mpr N.factorial_pos)]
  have hnat : (N.factorial : ℝ) ≤ (N : ℝ) ^ m * ((N - m).factorial : ℝ) := by
    exact_mod_cast factorial_le_pow_mul_factorial_sub hm
  have hpow_le : (N : ℝ) ^ m ≤ (A * X) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg N) hNX m
  calc X ^ (N - m) * (N.factorial : ℝ)
      ≤ X ^ (N - m) * ((N : ℝ) ^ m * ((N - m).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hnat (pow_nonneg hX (N - m))
    _ ≤ X ^ (N - m) * ((A * X) ^ m * ((N - m).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          (pow_nonneg hX (N - m))
    _ = A ^ m * X ^ N * ((N - m).factorial : ℝ) := by
        rw [mul_pow, ← mul_assoc, mul_left_comm (X ^ (N - m)), ← pow_add,
          Nat.sub_add_cancel hm]

private lemma exists_abs_sum_rootFreeEulerH_monomial_le (F : Type*) [Field F] [Finite F]
    (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ (N : ℕ) (X : ℝ), 0 ≤ X → (N : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * X →
      |∑ m ∈ Finset.range (N + 1),
          (iteratedDeriv m (rootFreeEulerH F) 0).re /
            ((m.factorial : ℝ) * ((N - m).factorial : ℝ)) * X ^ (N - m)| ≤
        C * (X ^ N / (N.factorial : ℝ)) := by
  have hq3_cast : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (show 3 ≤ Nat.card F from hq)
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_iteratedDeriv_rootFreeEulerH_div_factorial_le F hq
  set θ : ℝ := Real.exp 1 / (2.9 : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := (div_lt_one (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  set C : ℝ := C₀ * (1 - θ)⁻¹
  refine ⟨C, mul_pos hC₀_pos (inv_pos.mpr (sub_pos.mpr hθ1)), fun N X hX hNX ↦ ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ m ∈ Finset.range (N + 1),
      |(iteratedDeriv m (rootFreeEulerH F) 0).re /
          ((m.factorial : ℝ) * ((N - m).factorial : ℝ)) * X ^ (N - m)| ≤
        (C₀ * (X ^ N / (N.factorial : ℝ))) * θ ^ m := by
    intro m hm
    have hmN : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hcoeff : |(iteratedDeriv m (rootFreeEulerH F) 0).re| / (m.factorial : ℝ) ≤
        C₀ * (1 / ((2.9 : ℝ) * q)) ^ m := by
      refine (le_trans ?_ (hC₀ m))
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
    have hmon := pow_div_factorial_sub_le hmN hX hNX
    have hfac_nn : 0 ≤ (m.factorial : ℝ) * ((N - m).factorial : ℝ) := by positivity
    have hrew : |(iteratedDeriv m (rootFreeEulerH F) 0).re /
        ((m.factorial : ℝ) * ((N - m).factorial : ℝ)) * X ^ (N - m)| =
        (|(iteratedDeriv m (rootFreeEulerH F) 0).re| / (m.factorial : ℝ)) *
          (X ^ (N - m) / ((N - m).factorial : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_nonneg hfac_nn, abs_of_nonneg (pow_nonneg hX (N - m))]; ring
    have hθ_pow : (1 / ((2.9 : ℝ) * q)) ^ m * (Real.exp 1 * q) ^ m = θ ^ m := by
      rw [← mul_pow]; congr 1; dsimp only [θ]; field_simp [hq_pos.ne']
    rw [hrew]
    exact (mul_le_mul hcoeff hmon (div_nonneg (pow_nonneg hX _) (Nat.cast_nonneg _))
      (by positivity)).trans_eq (by rw [← hθ_pow]; ring)
  calc ∑ m ∈ Finset.range (N + 1),
        |(iteratedDeriv m (rootFreeEulerH F) 0).re /
            ((m.factorial : ℝ) * ((N - m).factorial : ℝ)) * X ^ (N - m)|
      ≤ (C₀ * (X ^ N / (N.factorial : ℝ))) * ∑ m ∈ Finset.range (N + 1), θ ^ m :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * (X ^ N / (N.factorial : ℝ))) * ∑' m : ℕ, θ ^ m :=
        mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hθ0 hθ1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hθ0 _)
          (mul_nonneg hC₀_pos.le (div_nonneg (pow_nonneg hX N) (Nat.cast_nonneg _)))
    _ = C * (X ^ N / (N.factorial : ℝ)) := by
        rw [tsum_geometric_of_lt_one hθ0 hθ1]; dsimp only [C]; ring

/-- Uniform upper bound `|polyQ F j X| ≤ C * (X ^ (j - 1) / (j - 1)!)` for `2 < Nat.card F`,
`0 ≤ X`, and `1 ≤ j ≤ e * q * X`. -/
theorem exists_abs_polyQ_le (F : Type*) [Field F] [Finite F] (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ X : ℝ, 0 ≤ X →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * X →
        |polyQ F j X| ≤ C * (X ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sum_rootFreeEulerH_monomial_le F hq
  refine ⟨C, hC_pos, fun X hX j hj hjX ↦ ?_⟩
  rw [polyQ_eq_sum_antidiagonal hj X,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m l ↦ (iteratedDeriv m (rootFreeEulerH F) 0).re /
        ((m.factorial : ℝ) * (l.factorial : ℝ)) * X ^ l) (j - 1)]
  exact hC (j - 1) X hX ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hjX)

/-- Uniform upper bound
`|deriv (polyQ F j) X| ≤ C * (if 2 ≤ j then X ^ (j - 2) / (j - 2)! else 0)`
for `2 < Nat.card F`, `0 ≤ X`, and `1 ≤ j ≤ e * q * X`. -/
theorem exists_abs_deriv_polyQ_le (F : Type*) [Field F] [Finite F] (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ X : ℝ, 0 ≤ X →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * X →
        |deriv (polyQ F j) X| ≤
          C * (if 2 ≤ j then X ^ (j - 2) / ((j - 2).factorial : ℝ) else 0) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sum_rootFreeEulerH_monomial_le F hq
  refine ⟨C, hC_pos, fun X hX j hj hjX ↦ ?_⟩
  split_ifs with hj2
  · rw [deriv_polyQ, show j - 1 = (j - 2) + 1 by omega]
    exact hC (j - 2) X hX ((Nat.cast_le.mpr (Nat.sub_le j 2)).trans hjX)
  · have hj1 : j = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp hj2)) hj
    rw [hj1, deriv_polyQ_one, abs_zero, mul_zero]

end PolyQBounds

/-! ### 6. Shifted Asymptotic for $N'(n + j - k, j)$ -/

section ShiftedRootFreeEstimate

private lemma log_add_pow_le_mul_log_pow {m j l : ℕ} (hm2 : 2 ≤ m) (hlj : l ≤ j)
    {A : ℝ} (hA : 0 ≤ A) (hj : (j : ℝ) ≤ A * Real.log (m : ℝ)) :
    Real.log ((m + j : ℕ) : ℝ) ^ l ≤
      Real.exp (A * Real.log (1 + A)) * Real.log (m : ℝ) ^ l := by
  have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1_lt
  have hlog_m_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1_lt
  have hlog_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hjm_le_A : (j : ℝ) / (m : ℝ) ≤ A :=
    (div_le_iff₀ hm_pos).mpr (hj.trans (mul_le_mul_of_nonneg_left hlog_le_m hA))
  have h1jm_pos : 0 < 1 + (j : ℝ) / (m : ℝ) := by positivity
  have hlog_add : Real.log ((m + j : ℕ) : ℝ) =
      Real.log (m : ℝ) + Real.log (1 + (j : ℝ) / (m : ℝ)) := by
    have hmul : ((m + j : ℕ) : ℝ) = (m : ℝ) * (1 + (j : ℝ) / (m : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']
    rw [hmul, Real.log_mul hm_pos.ne' h1jm_pos.ne']
  have hlog_1jm_le : Real.log (1 + (j : ℝ) / (m : ℝ)) ≤ Real.log (1 + A) :=
    Real.log_le_log h1jm_pos (by linarith)
  have hdiv : Real.log ((m + j : ℕ) : ℝ) / Real.log (m : ℝ) =
      1 + Real.log (1 + (j : ℝ) / (m : ℝ)) / Real.log (m : ℝ) := by
    rw [hlog_add, add_div, div_self hlog_m_pos.ne']
  have hnonneg : 0 ≤ 1 + Real.log (1 + (j : ℝ) / (m : ℝ)) / Real.log (m : ℝ) := by
    rw [← hdiv]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + j))) hlog_m_pos.le
  set u : ℝ := Real.log (1 + (j : ℝ) / (m : ℝ)) / Real.log (m : ℝ)
  have hu_exp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hratio_pow : (Real.log ((m + j : ℕ) : ℝ) / Real.log (m : ℝ)) ^ l ≤
      Real.exp (A * Real.log (1 + A)) := by
    rw [hdiv]
    calc (1 + u) ^ l
        ≤ (Real.exp u) ^ l := pow_le_pow_left₀ hnonneg hu_exp l
      _ = Real.exp ((l : ℝ) * u) := (Real.exp_nat_mul u l).symm
      _ ≤ Real.exp ((A * Real.log (m : ℝ)) * (Real.log (1 + A) / Real.log (m : ℝ))) := by
          refine Real.exp_le_exp.mpr (mul_le_mul ((Nat.cast_le.mpr hlj).trans hj)
            (div_le_div_of_nonneg_right hlog_1jm_le hlog_m_pos.le) ?_ (by positivity))
          exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hlog_m_pos.le
      _ = Real.exp (A * Real.log (1 + A)) := by congr 1; field_simp [hlog_m_pos.ne']
  calc Real.log ((m + j : ℕ) : ℝ) ^ l
      = (Real.log ((m + j : ℕ) : ℝ) / Real.log (m : ℝ)) ^ l * Real.log (m : ℝ) ^ l := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero l hlog_m_pos.ne')]
    _ ≤ Real.exp (A * Real.log (1 + A)) * Real.log (m : ℝ) ^ l :=
        mul_le_mul_of_nonneg_right hratio_pow (pow_nonneg hlog_m_pos.le l)

private lemma hasDerivAt_polyQ_comp_log_div {F : Type*} [Semiring F] (j : ℕ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ polyQ F j (Real.log t) / t)
      ((deriv (polyQ F j) (Real.log x) - polyQ F j (Real.log x)) / x ^ 2) x := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ polyQ F j (Real.log t))
      (deriv (polyQ F j) (Real.log x) * x⁻¹) x := by
    rw [deriv_polyQ]
    exact (hasDerivAt_polyQ (F := F) j (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')
  refine (hcomp.div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  field_simp [hx.ne']

private lemma mvt_monomial_term_le {m j r : ℕ} (hm2 : 2 ≤ m) (hrj : r ≤ j)
    {A y C_r val : ℝ} (hA : 0 < A) (hj : (j : ℝ) ≤ A * Real.log (m : ℝ))
    (hy_lo : (m : ℝ) < y) (hy_hi : y < ((m + j : ℕ) : ℝ))
    (hCr : 0 ≤ C_r) (hval0 : 0 ≤ val)
    (hval : val ≤ C_r * (Real.log y ^ (j - r) / ((j - r).factorial : ℝ))) :
    (j : ℝ) / y ^ 2 * val ≤
      (C_r * Real.exp (A * Real.log (1 + A)) * A ^ (r + 1)) *
        (Real.log (m : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ) ^ 2)) := by
  have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1_lt
  have hlog_m_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1_lt
  have hlogy_pos : 0 < Real.log y := Real.log_pos (hm1_lt.trans hy_lo)
  have hy_sq_inv : 1 / y ^ 2 ≤ 1 / (m : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hm_pos) (pow_le_pow_left₀ hm_pos.le hy_lo.le 2)
  have hlog_y_pow : Real.log y ^ (j - r) ≤
      Real.exp (A * Real.log (1 + A)) * Real.log (m : ℝ) ^ (j - r) :=
    (pow_le_pow_left₀ hlogy_pos.le (Real.log_le_log (hm_pos.trans hy_lo) hy_hi.le) (j - r)).trans
      (log_add_pow_le_mul_log_pow hm2 (Nat.sub_le j r) hA.le hj)
  have hinv_fac : 1 / ((j - r).factorial : ℝ) ≤ (j : ℝ) ^ r / (j.factorial : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (j - r).factorial_pos)
      (Nat.cast_pos.mpr j.factorial_pos), one_mul]
    exact_mod_cast factorial_le_pow_mul_factorial_sub hrj
  have hj_pow : (j : ℝ) ^ (r + 1) * Real.log (m : ℝ) ^ (j - r) ≤
      A ^ (r + 1) * Real.log (m : ℝ) ^ (j + 1) := by
    calc (j : ℝ) ^ (r + 1) * Real.log (m : ℝ) ^ (j - r)
        ≤ (A * Real.log (m : ℝ)) ^ (r + 1) * Real.log (m : ℝ) ^ (j - r) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j) hj (r + 1))
            (pow_nonneg hlog_m_pos.le _)
      _ = A ^ (r + 1) * (Real.log (m : ℝ) ^ (r + 1) * Real.log (m : ℝ) ^ (j - r)) := by
          rw [mul_pow, mul_assoc]
      _ = A ^ (r + 1) * Real.log (m : ℝ) ^ (j + 1) := by
          rw [← pow_add, show r + 1 + (j - r) = j + 1 by omega]
  calc (j : ℝ) / y ^ 2 * val
      ≤ ((j : ℝ) * (1 / (m : ℝ) ^ 2)) *
          (C_r * (Real.log y ^ (j - r) * (1 / ((j - r).factorial : ℝ)))) := by
        rw [div_eq_mul_one_div (j : ℝ), ← div_eq_mul_one_div (Real.log y ^ (j - r))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hy_sq_inv (Nat.cast_nonneg j)) hval hval0
          (by positivity)
    _ ≤ ((j : ℝ) * (1 / (m : ℝ) ^ 2)) *
          (C_r * ((Real.exp (A * Real.log (1 + A)) * Real.log (m : ℝ) ^ (j - r)) *
            ((j : ℝ) ^ r / (j.factorial : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hlog_y_pow hinv_fac (by positivity) (by positivity)) hCr) (by positivity)
    _ = C_r * Real.exp (A * Real.log (1 + A)) *
          ((j : ℝ) ^ (r + 1) * Real.log (m : ℝ) ^ (j - r)) /
          ((j.factorial : ℝ) * (m : ℝ) ^ 2) := by rw [pow_succ']; ring
    _ ≤ (C_r * Real.exp (A * Real.log (1 + A)) * A ^ (r + 1)) *
          (Real.log (m : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ) ^ 2)) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj_pow (by positivity))
          (by positivity)).trans_eq (by ring)

private lemma exists_polyQ_shift_sub_le (F : Type*) [Field F] [Finite F]
    (hq : 2 < Nat.card F) :
    ∃ D > 0, ∀ {m j : ℕ}, 2 ≤ m → 1 ≤ j →
      (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * Real.log (m : ℝ) →
        |(Nat.card F : ℝ) ^ (m + j) / ((m + j : ℕ) : ℝ) *
            polyQ F j (Real.log ((m + j : ℕ) : ℝ)) -
          (Nat.card F : ℝ) ^ (m + j) / (m : ℝ) * polyQ F j (Real.log (m : ℝ))| ≤
          D * ((Nat.card F : ℝ) ^ (m + j) *
            (Real.log (m : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ) ^ 2))) := by
  have hq3_cast : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (show 3 ≤ Nat.card F from hq)
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := by linarith
  set A : ℝ := Real.exp 1 * q
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set K_q : ℝ := Real.exp (A * Real.log (1 + A))
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := exists_abs_polyQ_le F hq
  obtain ⟨C_Q', hCQ'_pos, hCQ'⟩ := exists_abs_deriv_polyQ_le F hq
  set D : ℝ := C_Q * K_q * A ^ 2 + C_Q' * K_q * A ^ 3
  refine ⟨D, by dsimp [D, K_q]; positivity, fun {m j} hm2 hj1 hj_bound ↦ ?_⟩
  have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1_lt
  have hm_lt_mj : (m : ℝ) < ((m + j : ℕ) : ℝ) := by exact_mod_cast Nat.lt_add_of_pos_right hj1
  let f : ℝ → ℝ := fun t ↦ polyQ F j (Real.log t) / t
  let f' : ℝ → ℝ := fun t ↦ (deriv (polyQ F j) (Real.log t) - polyQ F j (Real.log t)) / t ^ 2
  have hf_cont : ContinuousOn f (Set.Icc (m : ℝ) ((m + j : ℕ) : ℝ)) := fun x hx ↦
    (hasDerivAt_polyQ_comp_log_div (F := F) j (hm_pos.trans_le hx.1)).continuousAt
      |>.continuousWithinAt
  obtain ⟨y, hy_mem, hy_slope⟩ := exists_hasDerivAt_eq_slope f f' hm_lt_mj hf_cont
    fun x hx ↦ hasDerivAt_polyQ_comp_log_div (F := F) j (hm_pos.trans hx.1)
  have hlogy_pos : 0 < Real.log y := Real.log_pos (hm1_lt.trans hy_mem.1)
  have hj_logy : (j : ℝ) ≤ A * Real.log y :=
    hj_bound.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos hy_mem.1.le) hA_pos.le)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hj1)
  have hdiff_f : f ((m + j : ℕ) : ℝ) - f (m : ℝ) = (j : ℝ) * f' y := by
    rw [show ((m + j : ℕ) : ℝ) - (m : ℝ) = (j : ℝ) by push_cast; ring] at hy_slope
    exact ((eq_div_iff hj_ne).mp hy_slope).symm.trans (mul_comm _ _)
  set E₁ : ℝ := Real.log (m : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ) ^ 2)
  have hF₂_le : (j : ℝ) / y ^ 2 * |polyQ F j (Real.log y)| ≤ (C_Q * K_q * A ^ 2) * E₁ :=
    mvt_monomial_term_le hm2 hj1 hA_pos hj_bound hy_mem.1 hy_mem.2 hCQ_pos.le (abs_nonneg _)
      (hCQ (Real.log y) hlogy_pos.le j hj1 hj_logy)
  have hF₁_le : (j : ℝ) / y ^ 2 * |deriv (polyQ F j) (Real.log y)| ≤
      (C_Q' * K_q * A ^ 3) * E₁ := by
    by_cases hj2 : 2 ≤ j
    · have hQ'_y := hCQ' (Real.log y) hlogy_pos.le j hj1 hj_logy
      simp only [hj2, ↓reduceIte] at hQ'_y
      exact mvt_monomial_term_le hm2 hj2 hA_pos hj_bound hy_mem.1 hy_mem.2 hCQ'_pos.le
        (abs_nonneg _) hQ'_y
    · have hj_eq1 : j = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp hj2)) hj1
      rw [hj_eq1, deriv_polyQ_one, abs_zero, mul_zero]; dsimp only [E₁]; positivity
  have hfac_q : q ^ (m + j) / ((m + j : ℕ) : ℝ) * polyQ F j (Real.log ((m + j : ℕ) : ℝ)) -
      q ^ (m + j) / (m : ℝ) * polyQ F j (Real.log (m : ℝ)) =
      q ^ (m + j) * ((j : ℝ) / y ^ 2 * deriv (polyQ F j) (Real.log y) -
        (j : ℝ) / y ^ 2 * polyQ F j (Real.log y)) := by
    have h1 : q ^ (m + j) / ((m + j : ℕ) : ℝ) * polyQ F j (Real.log ((m + j : ℕ) : ℝ)) -
        q ^ (m + j) / (m : ℝ) * polyQ F j (Real.log (m : ℝ)) =
        q ^ (m + j) * (f ((m + j : ℕ) : ℝ) - f (m : ℝ)) := by dsimp only [f]; ring
    rw [h1, hdiff_f]; dsimp only [f']; ring
  rw [hfac_q, abs_mul, abs_of_pos (pow_pos hq_pos _)]
  have hsum_f : |(j : ℝ) / y ^ 2 * deriv (polyQ F j) (Real.log y) -
      (j : ℝ) / y ^ 2 * polyQ F j (Real.log y)| ≤ D * E₁ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) / y ^ 2)]
    dsimp only [D]; linarith [hF₁_le, hF₂_le]
  exact (mul_le_mul_of_nonneg_left hsum_f (by positivity)).trans_eq (by ring)

/-- Uniform shifted estimate for `rootFreeMonicOmegaCount F (n + j - k) j` ($N'(n + j - k, j)$)
when `2 < Nat.card F`, `k < n`, and `j ≤ e * q * log (n - k)`. -/
theorem exists_rootFreeMonicOmegaCount_shift_sub_le (F : Type*) [Field F] [Finite F]
    (hq : 2 < Nat.card F) :
    ∃ C > 0, ∀ n k : ℕ, k < n →
      ∀ j : ℕ, (j : ℝ) ≤ Real.exp 1 * (Nat.card F : ℝ) * Real.log ((n - k : ℕ) : ℝ) →
        |(rootFreeMonicOmegaCount F (n + j - k) j : ℝ) -
            (Nat.card F : ℝ) ^ (n + j - k) / ((n - k : ℕ) : ℝ) *
              polyQ F j (Real.log ((n - k : ℕ) : ℝ))| ≤
          C * ((Nat.card F : ℝ) ^ (n + j - k) / ((n - k : ℕ) : ℝ)) *
            (Real.log ((n - k : ℕ) : ℝ) ^ (j + 1) /
              ((j.factorial : ℝ) * ((n - k : ℕ) : ℝ))) := by
  have hq3_cast : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (show 3 ≤ Nat.card F from hq)
  set q : ℝ := (Nat.card F : ℝ)
  set A : ℝ := Real.exp 1 * q
  have hA_pos : 0 < A := mul_pos (Real.exp_pos 1) (by linarith)
  set K_q : ℝ := Real.exp (A * Real.log (1 + A))
  have hK_pos : 0 < K_q := Real.exp_pos _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_rootFreeMonicOmegaCount_sub_polyQ_le F hq
  obtain ⟨D, hD_pos, hD⟩ := exists_polyQ_shift_sub_le F hq
  set C : ℝ := C₁ * (K_q / Real.log 2) + D
  refine ⟨C, by dsimp [C]; positivity, fun n k hkn j hj_bound ↦ ?_⟩
  set m : ℕ := n - k
  have hm1 : 1 ≤ m := Nat.sub_pos_of_lt hkn
  rw [show n + j - k = m + j by omega]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp only [add_zero]
    rw [rootFreeMonicOmegaCount_eq_zero_of_pos_of_zero hm1, polyQ_zero, Nat.cast_zero, mul_zero,
      sub_zero, abs_zero]
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    positivity
  · rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
    · exfalso
      rw [← hm_eq1] at hj_bound
      simp only [Nat.cast_one, Real.log_one, mul_zero] at hj_bound
      linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1]
    · have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
      have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1_lt
      have hlog_m_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1_lt
      have hm_le_mj : (m : ℝ) ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m j
      have herr_mj := hC₁ (m + j) (Nat.le_add_right_of_le hm1) j
        (hj_bound.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos hm_le_mj) hA_pos.le))
      set E₁ : ℝ := Real.log (m : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ) ^ 2)
      have hE₂_le :
          ((q ^ (m + j) / ((m + j : ℕ) : ℝ)) *
            (Real.log ((m + j : ℕ) : ℝ) ^ j / ((j.factorial : ℝ) * ((m + j : ℕ) : ℝ)))) ≤
            (K_q / Real.log 2) * (q ^ (m + j) * E₁) := by
        have hlog_j := log_add_pow_le_mul_log_pow hm2 le_rfl hA_pos.le hj_bound
        have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (m : ℝ) :=
          (one_le_inv_mul₀ hlog2_pos).mpr (Real.log_le_log two_pos (by exact_mod_cast hm2))
        have hlog_step : Real.log (m : ℝ) ^ j ≤ (Real.log 2)⁻¹ * Real.log (m : ℝ) ^ (j + 1) := by
          calc Real.log (m : ℝ) ^ j = 1 * Real.log (m : ℝ) ^ j := (one_mul _).symm
            _ ≤ ((Real.log 2)⁻¹ * Real.log (m : ℝ)) * Real.log (m : ℝ) ^ j :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg hlog_m_pos.le j)
            _ = (Real.log 2)⁻¹ * Real.log (m : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
        have hnum : Real.log ((m + j : ℕ) : ℝ) ^ j ≤
            (K_q / Real.log 2) * Real.log (m : ℝ) ^ (j + 1) :=
          hlog_j.trans ((mul_le_mul_of_nonneg_left hlog_step hK_pos.le).trans_eq (by ring))
        have hden : (j.factorial : ℝ) * (m : ℝ) ^ 2 ≤
            (j.factorial : ℝ) * ((m + j : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hm_le_mj 2) (Nat.cast_nonneg _)
        calc (q ^ (m + j) / ((m + j : ℕ) : ℝ)) *
              (Real.log ((m + j : ℕ) : ℝ) ^ j / ((j.factorial : ℝ) * ((m + j : ℕ) : ℝ)))
            = q ^ (m + j) *
                (Real.log ((m + j : ℕ) : ℝ) ^ j /
                  ((j.factorial : ℝ) * ((m + j : ℕ) : ℝ) ^ 2)) := by ring
          _ ≤ q ^ (m + j) * (((K_q / Real.log 2) * Real.log (m : ℝ) ^ (j + 1)) /
                ((j.factorial : ℝ) * (m : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum
                (mul_pos (Nat.cast_pos.mpr j.factorial_pos) (sq_pos_of_pos hm_pos)) hden)
                (by positivity)
          _ = (K_q / Real.log 2) * (q ^ (m + j) * E₁) := by dsimp only [E₁]; ring
      have hj_fac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      calc |(rootFreeMonicOmegaCount F (m + j) j : ℝ) -
            q ^ (m + j) / (m : ℝ) * polyQ F j (Real.log (m : ℝ))|
          ≤ C₁ * ((q ^ (m + j) / ((m + j : ℕ) : ℝ)) *
              (Real.log ((m + j : ℕ) : ℝ) ^ j / ((j.factorial : ℝ) * ((m + j : ℕ) : ℝ)))) +
            D * (q ^ (m + j) * E₁) :=
            (abs_sub_le _ _ _).trans (add_le_add (by simpa only [mul_assoc] using herr_mj)
              (hD hm2 hj1 hj_bound))
        _ ≤ C₁ * ((K_q / Real.log 2) * (q ^ (m + j) * E₁)) + D * (q ^ (m + j) * E₁) :=
            add_le_add (mul_le_mul_of_nonneg_left hE₂_le hC₁_pos.le) le_rfl
        _ = C * (q ^ (m + j) / (m : ℝ)) *
              (Real.log (m : ℝ) ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ))) := by
            dsimp only [C, E₁]; field_simp [hm_pos.ne', hj_fac_ne]

end ShiftedRootFreeEstimate

/-! ### 7. Concrete `ZMod 3` Split Evaluation and Joint Non-Vacuity Witness -/

section Witnesses

/-- Over `ZMod 3` (`q = 3 > 2`), the head/tail split identity
`monicOmegaCount_eq_headRootFreeSum_add_tailRootFreeSum` instantiates cleanly at `n = 4, k = 2`
(`1 ≤ 2` and `2 ≤ 4 / 2`). -/
theorem monicOmegaCount_zmod_three_four_two_split :
    monicOmegaCount (ZMod 3) 4 2 =
      headRootFreeSum (ZMod 3) 4 2 + tailRootFreeSum (ZMod 3) 4 2 :=
  monicOmegaCount_eq_headRootFreeSum_add_tailRootFreeSum (ZMod 3) (by decide) (by norm_num)

/-- Joint non-vacuity witness over `F = ZMod 3` (`Nat.card (ZMod 3) = 3 > 2`) at `B = 3 ≥ 2`,
`n = 6`, `k = 2` (`k ≤ n / B` and `k < n`), and `j = 2` (`1 ≤ j ≤ e * 3 * log 4`): all domain and
cutoff hypotheses of `exists_tailRootFreeSum_le` and
`exists_rootFreeMonicOmegaCount_shift_sub_le` hold simultaneously with nontrivial `j ≥ 2`. -/
theorem zmod_three_shifted_rootFree_witness :
    2 < Nat.card (ZMod 3) ∧
      (2 : ℝ) ≤ (6 : ℝ) / (3 : ℝ) ∧
      2 < 6 ∧
      ((2 : ℕ) : ℝ) ≤ Real.exp 1 * (Nat.card (ZMod 3) : ℝ) * Real.log ((6 - 2 : ℕ) : ℝ) := by
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  refine ⟨by rw [hcard]; decide, by norm_num, by decide, ?_⟩
  rw [hcard]
  have hgoal : (2 : ℝ) ≤ Real.exp 1 * 3 * Real.log 4 := by
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  simpa using hgoal

end Witnesses

end Papers.arxiv_2206_12743
