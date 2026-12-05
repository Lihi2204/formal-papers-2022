module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_07425.TailMoments

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Order Smooth Neural Network Approximation

Formalizes monomial moment bounds, Bochner-Taylor remainder estimates, and high-order pointwise
and uniform convergence rates for $C^N([a, b], E)$ functions (Theorem 14, , eqs.
–) of George A. Anastassiou, *"Algebraic function based Banach space valued
ordinary and fractional neural network approximations"* (`arXiv:2202.07425v1`).

## Main declarations

- `Papers.arxiv_2202_07425.abs_intervalNeuralNetNum_sub_pow_le`: monomial moment bound for
  $|A_n^*((\cdot - x)^j)(x)|$ (eq. ).
- `Papers.arxiv_2202_07425.norm_taylorRemainderSum_le`: Bochner-Taylor remainder sum estimate
  $\|\Lambda_n(x)\|$ (eq. ).
- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_smooth`,
  `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_smooth_of_deriv_eq_zero`,
  `Papers.arxiv_2202_07425.supNormOn_intervalNeuralNet_sub_le_smooth`,
  `Papers.arxiv_2202_07425.tendsto_supNormOn_intervalNeuralNet_sub_smooth`,
  `Papers.arxiv_2202_07425.tendsto_intervalNeuralNet_smooth`: Theorem 14 (,
  eqs. – and convergence).

## Source correspondence

- Monomial moment bound (–): `abs_intervalNeuralNetNum_sub_pow_le`
- Taylor remainder sum bound (–): `norm_taylorRemainderSum_le`
- Theorem 14 (i) (, eq. ): `norm_intervalNeuralNet_sub_le_smooth`
- Theorem 14 (ii) (, eq. ):
  `norm_intervalNeuralNet_sub_le_smooth_of_deriv_eq_zero`
- Theorem 14 (iii) and convergence (, eq. ):
  `supNormOn_intervalNeuralNet_sub_le_smooth`, `tendsto_supNormOn_intervalNeuralNet_sub_smooth`,
  `tendsto_intervalNeuralNet_smooth`

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2202_07425

/-! ### Monomial Moments, Taylor Remainder Sum, and Theorem 14 -/

section SmoothApproximation

/-- Monomial moment bound for the unnormalized operator $A_n^*$:
for $m \ge 1$, $j \ge 1$, $\alpha < 1$, $n^{1 - \alpha} > 2$, and $x \in [a, b]$,
$|A_n^*((\cdot - x)^j)(x)| \le
\frac{1}{n^{\alpha j}} + \frac{(b - a)^j}{4 m (n^{1 - \alpha} - 2)^{2m}}$. -/
theorem abs_intervalNeuralNetNum_sub_pow_le {m n j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {a b α : ℝ} (hα1 : α < 1) (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    {x : ℝ} (hx : x ∈ Icc a b) :
    |intervalNeuralNetNum m n a b (fun t ↦ (t - x) ^ j) x| ≤
      1 / (n : ℝ) ^ (α * (j : ℝ)) +
        (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hα1 hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hd : 0 < 1 / (n : ℝ) ^ α := one_div_pos.mpr (Real.rpow_pos_of_pos hn_rpos α)
  have hnd_eq : (n : ℝ) * (1 / (n : ℝ) ^ α) = (n : ℝ) ^ (1 - α) := by
    rw [mul_one_div, Real.rpow_sub hn_rpos, Real.rpow_one]
  have hnd : 2 < (n : ℝ) * (1 / (n : ℝ) ^ α) := hnd_eq ▸ hn
  have htail := sum_tail_rpow_le hm hn_pos hd hnd (by exact_mod_cast hj : (0 : ℝ) < (j : ℝ)) hx
  have hpow_d : (1 / (n : ℝ) ^ α) ^ (j : ℝ) = 1 / (n : ℝ) ^ (α * (j : ℝ)) := by
    rw [one_div, Real.inv_rpow (Real.rpow_nonneg hn_rpos.le α), ← Real.rpow_mul hn_rpos.le,
      one_div]
  have hpow_ba : (b - a) ^ (j : ℝ) = (b - a) ^ j := Real.rpow_natCast (b - a) j
  rw [hpow_d, hpow_ba, hnd_eq] at htail
  rw [intervalNeuralNetNum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans htail)
  rw [smul_eq_mul, abs_mul, abs_of_nonneg (algebraicActivation_nonneg hm _), abs_pow,
    Real.rpow_natCast |(k : ℝ) / (n : ℝ) - x| j]

private lemma norm_taylor_remainder_term_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ N f (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖∫ t in x..y, ((y - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) •
        (iteratedDerivWithin N f (Icc a b) t - iteratedDerivWithin N f (Icc a b) x)‖ ≤
      (2 * supNormOn (iteratedDerivWithin N f (Icc a b)) a b / (N.factorial : ℝ)) *
        |y - x| ^ N := by
  set gN : ℝ → E := iteratedDerivWithin N f (Icc a b)
  have hgN_cont : ContinuousOn gN (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hM_nn : 0 ≤ supNormOn gN a b := supNormOn_nonneg gN a b
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hbd : ∀ t ∈ uIcc x y,
      ‖((y - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) • (gN t - gN x)‖ ≤
        ((2 * supNormOn gN a b) / ((N - 1).factorial : ℝ)) * |y - t| ^ (N - 1) := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg ((N - 1).factorial) : (0 : ℝ) ≤ _)]
    have hdiff : ‖gN t - gN x‖ ≤ 2 * supNormOn gN a b :=
      (norm_sub_le _ _).trans (by
        linarith [norm_le_supNormOn hgN_cont (hsub ht), norm_le_supNormOn hgN_cont hx])
    calc |y - t| ^ (N - 1) / ((N - 1).factorial : ℝ) * ‖gN t - gN x‖
        ≤ |y - t| ^ (N - 1) / ((N - 1).factorial : ℝ) * (2 * supNormOn gN a b) := by gcongr
      _ = ((2 * supNormOn gN a b) / ((N - 1).factorial : ℝ)) * |y - t| ^ (N - 1) := by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  change ‖∫ t in x..y, ((y - t) ^ m / (m.factorial : ℝ)) • (gN t - gN x)‖ ≤
    (2 * supNormOn gN a b / ((m + 1).factorial : ℝ)) * |y - x| ^ (m + 1)
  have hbd' : ∀ t ∈ uIcc x y,
      ‖((y - t) ^ m / (m.factorial : ℝ)) • (gN t - gN x)‖ ≤
        ((2 * supNormOn gN a b) / (m.factorial : ℝ)) * |y - t| ^ m := hbd
  rcases le_total x y with hxy | hyx
  · have hint : IntervalIntegrable
        (fun t ↦ ((2 * supNormOn gN a b) / (m.factorial : ℝ)) * (y - t) ^ m) volume x y :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow m)).intervalIntegrable
    have hle := intervalIntegral.norm_integral_le_of_norm_le hxy (Eventually.of_forall fun t ht ↦
      (hbd' t (uIcc_of_le hxy ▸ Ioc_subset_Icc_self ht)).trans_eq (by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2)])) hint
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) y (a := x) (b := y)
    rw [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero] at hcomp
    rw [hcomp, abs_of_nonneg (sub_nonneg.mpr hxy), Nat.factorial_succ]
    push_cast
    field_simp
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hint : IntervalIntegrable
        (fun t ↦ ((2 * supNormOn gN a b) / (m.factorial : ℝ)) * (t - y) ^ m) volume y x :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow m)).intervalIntegrable
    have hle := intervalIntegral.norm_integral_le_of_norm_le hyx (Eventually.of_forall fun t ht ↦
      (hbd' t (uIcc_of_ge hyx ▸ Ioc_subset_Icc_self ht)).trans_eq (by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub])) hint
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) y (a := y) (b := x)
    rw [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero] at hcomp
    rw [hcomp, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, Nat.factorial_succ]
    push_cast
    field_simp

private lemma norm_taylor_remainder_term_le_modulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ N f (Icc a b)) {x y δ : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : |y - x| ≤ δ) :
    ‖∫ t in x..y, ((y - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) •
        (iteratedDerivWithin N f (Icc a b) t - iteratedDerivWithin N f (Icc a b) x)‖ ≤
      modulusOn (iteratedDerivWithin N f (Icc a b)) a b δ * (δ ^ N / (N.factorial : ℝ)) := by
  set gN : ℝ → E := iteratedDerivWithin N f (Icc a b)
  have hgN_cont : ContinuousOn gN (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hω_nn : 0 ≤ modulusOn gN a b δ := modulusOn_nonneg gN a b δ
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hxy
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hbd : ∀ t ∈ uIcc x y,
      ‖((y - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) • (gN t - gN x)‖ ≤
        (modulusOn gN a b δ / ((N - 1).factorial : ℝ)) * |y - t| ^ (N - 1) := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg ((N - 1).factorial) : (0 : ℝ) ≤ _)]
    have htx_le : |t - x| ≤ δ := by
      rcases le_total x y with hle | hle
      · rw [uIcc_of_le hle] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact (sub_le_sub_right ht.2 x).trans ((le_abs_self _).trans hxy)
      · rw [uIcc_of_ge hle] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
        have h1 : x - t ≤ x - y := sub_le_sub_left ht.1 x
        have h2 : x - y ≤ |y - x| := by rw [← neg_sub y x]; exact neg_le_abs _
        exact h1.trans (h2.trans hxy)
    have hdiff : ‖gN t - gN x‖ ≤ modulusOn gN a b δ :=
      norm_sub_le_modulusOn hgN_cont (hsub ht) hx htx_le
    calc |y - t| ^ (N - 1) / ((N - 1).factorial : ℝ) * ‖gN t - gN x‖
        ≤ |y - t| ^ (N - 1) / ((N - 1).factorial : ℝ) * modulusOn gN a b δ := by gcongr
      _ = (modulusOn gN a b δ / ((N - 1).factorial : ℝ)) * |y - t| ^ (N - 1) := by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  change ‖∫ t in x..y, ((y - t) ^ m / (m.factorial : ℝ)) • (gN t - gN x)‖ ≤
    modulusOn gN a b δ * (δ ^ (m + 1) / ((m + 1).factorial : ℝ))
  have hbd' : ∀ t ∈ uIcc x y,
      ‖((y - t) ^ m / (m.factorial : ℝ)) • (gN t - gN x)‖ ≤
        (modulusOn gN a b δ / (m.factorial : ℝ)) * |y - t| ^ m := hbd
  rcases le_total x y with hle | hle
  · have hint : IntervalIntegrable
        (fun t ↦ (modulusOn gN a b δ / (m.factorial : ℝ)) * (y - t) ^ m) volume x y :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow m)).intervalIntegrable
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun t ht ↦
        (hbd' t (uIcc_of_le hle ▸ Ioc_subset_Icc_self ht)).trans_eq (by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.2)])) hint
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) y (a := x) (b := y)
    rw [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero] at hcomp
    rw [intervalIntegral.integral_const_mul, hcomp] at hint_norm
    have hpow : (y - x) ^ (m + 1) ≤ δ ^ (m + 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hle) ((le_abs_self _).trans hxy) (m + 1)
    refine hint_norm.trans ?_
    calc modulusOn gN a b δ / (m.factorial : ℝ) * ((y - x) ^ (m + 1) / ((m : ℝ) + 1))
        ≤ modulusOn gN a b δ / (m.factorial : ℝ) * (δ ^ (m + 1) / ((m : ℝ) + 1)) := by gcongr
      _ = modulusOn gN a b δ * (δ ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hint : IntervalIntegrable
        (fun t ↦ (modulusOn gN a b δ / (m.factorial : ℝ)) * (t - y) ^ m) volume y x :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow m)).intervalIntegrable
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun t ht ↦
        (hbd' t (uIcc_of_ge hle ▸ Ioc_subset_Icc_self ht)).trans_eq (by
          rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub])) hint
    have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) y (a := y) (b := x)
    rw [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero] at hcomp
    rw [intervalIntegral.integral_const_mul, hcomp] at hint_norm
    have hpow : (x - y) ^ (m + 1) ≤ δ ^ (m + 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hle) (by rw [← neg_sub y x]; exact (neg_le_abs _).trans hxy)
        (m + 1)
    refine hint_norm.trans ?_
    calc modulusOn gN a b δ / (m.factorial : ℝ) * ((x - y) ^ (m + 1) / ((m : ℝ) + 1))
        ≤ modulusOn gN a b δ / (m.factorial : ℝ) * (δ ^ (m + 1) / ((m : ℝ) + 1)) := by gcongr
      _ = modulusOn gN a b δ * (δ ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp

/-- Bochner–Taylor remainder sum estimate:
for $f \in C^N([a, b], E)$ with $N \ge 1$, $m \ge 1$, $\alpha < 1$, $n^{1 - \alpha} > 2$, and
$x \in [a, b]$,
$\|\Lambda_n(x)\| \le \frac{\omega_1(f_{[a, b]}^{(N)}, n^{-\alpha})_{[a, b]}}{N! n^{\alpha N}} +
\frac{\|f_{[a, b]}^{(N)}\|_{\infty, [a, b]} (b - a)^N}{N! \cdot 2m (n^{1 - \alpha} - 2)^{2m}}$. -/
theorem norm_taylorRemainderSum_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a b α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k) •
          ∫ t in x..((k : ℝ) / n),
            (((k : ℝ) / n - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) •
              (iteratedDerivWithin N f (Icc a b) t - iteratedDerivWithin N f (Icc a b) x)‖ ≤
      modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
        ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
      supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
        ((N.factorial : ℝ) * 2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hα1 hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set gN : ℝ → E := iteratedDerivWithin N f (Icc a b)
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  let δ : ℝ := 1 / (n : ℝ) ^ α
  have hδ_pos : 0 < δ := one_div_pos.mpr (Real.rpow_pos_of_pos hn_rpos α)
  have hnd_eq : (n : ℝ) * δ = (n : ℝ) ^ (1 - α) := by
    dsimp [δ]
    rw [mul_one_div, Real.rpow_sub hn_rpos, Real.rpow_one]
  have hnd : 2 < (n : ℝ) * δ := hnd_eq ▸ hn
  let ωN : ℝ := modulusOn gN a b δ
  let M : ℝ := supNormOn gN a b
  have hω_nn : 0 ≤ ωN := modulusOn_nonneg gN a b δ
  have hM_nn : 0 ≤ M := supNormOn_nonneg gN a b
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (hx.1.trans hx.2)
  have hden_pos : 0 < (n : ℝ) ^ (1 - α) - 2 := sub_pos.mpr hn
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab_eq | hab_lt
  · have hsum0 : (∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) •
        ∫ t in x..((k : ℝ) / n),
          (((k : ℝ) / n - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) • (gN t - gN x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_mem := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk
      have hkx : (k : ℝ) / (n : ℝ) = x := by linarith [hx.1, hx.2, hk_mem.1, hk_mem.2, hab_eq]
      simp [hkx]
    rw [hsum0, norm_zero]
    positivity
  · let γ : ℤ → E := fun k ↦ ∫ t in x..((k : ℝ) / n),
      (((k : ℝ) / n - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) • (gN t - gN x)
    have hnorm_sum : ‖∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) • γ k‖ ≤
        ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _)]
    let S0 : Finset ℤ := S.filter fun k : ℤ ↦ |(k : ℝ) / (n : ℝ) - x| ≤ δ
    let SR : Finset ℤ := S.filter fun k : ℤ ↦ δ < (k : ℝ) / (n : ℝ) - x
    let SL : Finset ℤ := S.filter fun k : ℤ ↦ δ < x - (k : ℝ) / (n : ℝ)
    have hsplit3 : ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖ =
        (∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖) +
        (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖) +
        (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖) := by
      dsimp [S0, SR, SL]
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases le_or_gt |(k : ℝ) / (n : ℝ) - x| δ with h1 | h1
      · have hpair := abs_le.mp h1
        have hR : ¬ (δ < (k : ℝ) / (n : ℝ) - x) := by linarith
        have hL : ¬ (δ < x - (k : ℝ) / (n : ℝ)) := by linarith
        simp [h1, hR, hL]
      · have hnot : ¬ (|(k : ℝ) / (n : ℝ) - x| ≤ δ) := not_le.mpr h1
        rcases lt_abs.mp h1 with hpos | hneg
        · have hL : ¬ (δ < x - (k : ℝ) / (n : ℝ)) := by linarith
          simp [hnot, hpos, hL]
        · have hR : ¬ (δ < (k : ℝ) / (n : ℝ) - x) := by linarith
          have hL : δ < x - (k : ℝ) / (n : ℝ) := by linarith
          simp [hnot, hR, hL]
    have hW0 : ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
        fun _ _ _ ↦ algebraicActivation_nonneg hm _).trans
        ((summable_algebraicActivation_sub hm ((n : ℝ) * x)).sum_le_tsum S
          (fun _ _ ↦ algebraicActivation_nonneg hm _) |>.trans_eq
          (tsum_algebraicActivation_sub hm ((n : ℝ) * x)))
    have hB0 : ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖ ≤
        ωN * (δ ^ N / (N.factorial : ℝ)) := by
      calc ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖
          ≤ ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) *
              (ωN * (δ ^ N / (N.factorial : ℝ))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            have hk_mem := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1
            exact mul_le_mul_of_nonneg_left
              (norm_taylor_remainder_term_le_modulus hN hab_lt hf hx hk_mem hk.2)
              (algebraicActivation_nonneg hm _)
        _ = (ωN * (δ ^ N / (N.factorial : ℝ))) *
              ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (ωN * (δ ^ N / (N.factorial : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left hW0 (by positivity)
        _ = ωN * (δ ^ N / (N.factorial : ℝ)) := mul_one _
    let Q1 : ℝ := 1 / (4 * (m : ℝ) * ((n : ℝ) * δ - 2) ^ (2 * m))
    have hQ1_nn : 0 ≤ Q1 := by dsimp [Q1]; positivity
    have hright_tail : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) ≤ Q1 := by
      let fR : ℤ → ℝ := fun k ↦
        if (n : ℝ) * δ ≤ (k : ℝ) - (n : ℝ) * x then algebraicActivation m ((n : ℝ) * x - k)
        else 0
      have hfR_sum : Summable fR :=
        (summable_algebraicActivation_sub hm ((n : ℝ) * x)).of_nonneg_of_le
          (fun k ↦ by dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm])
          (fun k ↦ by dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm])
      have hle1 : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) ≤ ∑ k ∈ S, fR k := by
        dsimp [SR]
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp [fR]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; apply h2
          have hmul := mul_lt_mul_of_pos_left h1 hn_rpos
          rw [mul_sub, mul_div_cancel₀ _ hn_rpos.ne'] at hmul
          exact hmul.le
        · exact algebraicActivation_nonneg hm _
        · exact le_rfl
      exact hle1.trans ((hfR_sum.sum_le_tsum S fun k _ ↦ by
        dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm]).trans
        (tsum_algebraicActivation_tail_one_sided_right hm hnd ((n : ℝ) * x)).le)
    have hleft_tail : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) ≤ Q1 := by
      let fL : ℤ → ℝ := fun k ↦
        if (n : ℝ) * δ ≤ (n : ℝ) * x - (k : ℝ) then algebraicActivation m ((n : ℝ) * x - k)
        else 0
      have hfL_sum : Summable fL :=
        (summable_algebraicActivation_sub hm ((n : ℝ) * x)).of_nonneg_of_le
          (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
          (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
      have hle1 : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) ≤ ∑ k ∈ S, fL k := by
        dsimp [SL]
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp [fL]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; apply h2
          have hmul := mul_lt_mul_of_pos_left h1 hn_rpos
          rw [mul_sub, mul_div_cancel₀ _ hn_rpos.ne'] at hmul
          exact hmul.le
        · exact algebraicActivation_nonneg hm _
        · exact le_rfl
      exact hle1.trans ((hfL_sum.sum_le_tsum S fun k _ ↦ by
        dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm]).trans
        (tsum_algebraicActivation_tail_one_sided_left hm hnd ((n : ℝ) * x)).le)
    have hBR : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖ ≤
        (2 * M / (N.factorial : ℝ)) * (b - x) ^ N * Q1 := by
      calc ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖
          ≤ ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) *
              ((2 * M / (N.factorial : ℝ)) * (b - x) ^ N) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            have hk_mem := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1
            have hle_bx : |(k : ℝ) / (n : ℝ) - x| ≤ b - x := by
              rw [abs_of_pos (hδ_pos.trans hk.2)]
              exact sub_le_sub_right hk_mem.2 x
            have hpow : |(k : ℝ) / (n : ℝ) - x| ^ N ≤ (b - x) ^ N :=
              pow_le_pow_left₀ (abs_nonneg _) hle_bx N
            refine mul_le_mul_of_nonneg_left
              ((norm_taylor_remainder_term_le hN hab_lt hf hx hk_mem).trans ?_)
              (algebraicActivation_nonneg hm _)
            gcongr
        _ = ((2 * M / (N.factorial : ℝ)) * (b - x) ^ N) *
              ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ ((2 * M / (N.factorial : ℝ)) * (b - x) ^ N) * Q1 :=
            mul_le_mul_of_nonneg_left hright_tail (by have := sub_nonneg.mpr hx.2; positivity)
    have hBL : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖ ≤
        (2 * M / (N.factorial : ℝ)) * (x - a) ^ N * Q1 := by
      calc ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖
          ≤ ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) *
              ((2 * M / (N.factorial : ℝ)) * (x - a) ^ N) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            have hk_mem := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1
            have hle_xa : |(k : ℝ) / (n : ℝ) - x| ≤ x - a := by
              rw [abs_of_neg (by linarith), neg_sub]
              exact sub_le_sub_left hk_mem.1 x
            have hpow : |(k : ℝ) / (n : ℝ) - x| ^ N ≤ (x - a) ^ N :=
              pow_le_pow_left₀ (abs_nonneg _) hle_xa N
            refine mul_le_mul_of_nonneg_left
              ((norm_taylor_remainder_term_le hN hab_lt hf hx hk_mem).trans ?_)
              (algebraicActivation_nonneg hm _)
            gcongr
        _ = ((2 * M / (N.factorial : ℝ)) * (x - a) ^ N) *
              ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ ((2 * M / (N.factorial : ℝ)) * (x - a) ^ N) * Q1 :=
            mul_le_mul_of_nonneg_left hleft_tail (by have := sub_nonneg.mpr hx.1; positivity)
    have hpowN : (x - a) ^ N + (b - x) ^ N ≤ (b - a) ^ N := by
      have hsub1 : (0 : ℝ) ≤ x - a := sub_nonneg.mpr hx.1
      have hsub2 : (0 : ℝ) ≤ b - x := sub_nonneg.mpr hx.2
      have hle_sum : ∀ k : ℕ, 1 ≤ k → (x - a) ^ k + (b - x) ^ k ≤ (b - a) ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk_pos
          · simp
          · have ih' := ih hk_pos
            have h1 : 0 ≤ (x - a) * (b - x) ^ k := mul_nonneg hsub1 (pow_nonneg hsub2 k)
            have h2 : 0 ≤ (b - x) * (x - a) ^ k := mul_nonneg hsub2 (pow_nonneg hsub1 k)
            calc (x - a) ^ (k + 1) + (b - x) ^ (k + 1)
                = (x - a) * (x - a) ^ k + (b - x) * (b - x) ^ k := by ring
              _ ≤ ((x - a) + (b - x)) * ((x - a) ^ k + (b - x) ^ k) := by linarith
              _ = (b - a) * ((x - a) ^ k + (b - x) ^ k) := by ring_nf
              _ ≤ (b - a) * (b - a) ^ k := mul_le_mul_of_nonneg_left ih' hba_nn
              _ = (b - a) ^ (k + 1) := by ring
      exact hle_sum N hN
    have hterm1 : ωN * (δ ^ N / (N.factorial : ℝ)) =
        ωN / ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) := by
      dsimp [δ]
      rw [one_div, inv_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) N,
        ← Real.rpow_mul hn_rpos.le]
      ring
    have hterm2 : (2 * M / (N.factorial : ℝ)) * (b - a) ^ N * Q1 =
        M * (b - a) ^ N /
          ((N.factorial : ℝ) * 2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
      dsimp [Q1]
      rw [hnd_eq]
      ring
    calc ‖∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) • γ k‖
        ≤ ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖ := hnorm_sum
      _ = (∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖) +
          (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖) +
          (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * ‖γ k‖) := hsplit3
      _ ≤ ωN * (δ ^ N / (N.factorial : ℝ)) +
          ((2 * M / (N.factorial : ℝ)) * ((x - a) ^ N + (b - x) ^ N) * Q1) := by
          linarith
      _ ≤ ωN * (δ ^ N / (N.factorial : ℝ)) +
          ((2 * M / (N.factorial : ℝ)) * (b - a) ^ N * Q1) := by
          have hcoef : 0 ≤ (2 * M / (N.factorial : ℝ)) * Q1 := by positivity
          have hmul : (2 * M / (N.factorial : ℝ)) * ((x - a) ^ N + (b - x) ^ N) * Q1 ≤
              (2 * M / (N.factorial : ℝ)) * (b - a) ^ N * Q1 := by
            have h1 : (2 * M / (N.factorial : ℝ)) * ((x - a) ^ N + (b - x) ^ N) * Q1 =
                ((2 * M / (N.factorial : ℝ)) * Q1) * ((x - a) ^ N + (b - x) ^ N) := by ring
            have h2 : (2 * M / (N.factorial : ℝ)) * (b - a) ^ N * Q1 =
                ((2 * M / (N.factorial : ℝ)) * Q1) * (b - a) ^ N := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left hpowN hcoef
          linarith
      _ = ωN / ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
          M * (b - a) ^ N /
            ((N.factorial : ℝ) * 2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
          rw [hterm1, hterm2]

private lemma intervalNeuralNetNum_sub_eq_taylor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m n : ℕ) (hn_pos : 0 < n) {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    intervalNeuralNetNum m n a b f x - intervalNeuralNetDenom m n a b x • f x =
      (∑ j ∈ Finset.Icc 1 N,
        intervalNeuralNetNum m n a b (fun t ↦ (t - x) ^ j) x •
          ((j.factorial : ℝ)⁻¹ • iteratedDerivWithin j f (Icc a b) x)) +
      ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k) •
          ∫ t in x..((k : ℝ) / n),
            (((k : ℝ) / n - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) •
              (iteratedDerivWithin N f (Icc a b) t - iteratedDerivWithin N f (Icc a b) x) := by
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  have htay_k : ∀ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n) -
      algebraicActivation m ((n : ℝ) * x - k) • f x =
      (∑ j ∈ Finset.Icc 1 N,
        algebraicActivation m ((n : ℝ) * x - k) •
          ((((k : ℝ) / n - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x)) +
      algebraicActivation m ((n : ℝ) * x - k) •
        ∫ t in x..((k : ℝ) / n),
          (((k : ℝ) / n - t) ^ (N - 1) / ((N - 1).factorial : ℝ)) •
            (iteratedDerivWithin N f (Icc a b) t - iteratedDerivWithin N f (Icc a b) x) := by
    intro k hk
    have hk_mem := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk
    have htay := taylor_within_eq_sum_add_integral_sub hN hf hk_mem hx
    have hsplit_range : (∑ j ∈ Finset.range (N + 1),
        (((k : ℝ) / n - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x) =
        f x + ∑ j ∈ Finset.Icc 1 N,
          (((k : ℝ) / n - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
        iteratedDerivWithin_zero, add_comm (f x)]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun j _ ↦ rfl)
    rw [hsplit_range, add_assoc] at htay
    have hsub := sub_eq_of_eq_add' htay
    rw [← smul_sub, hsub, smul_add, Finset.smul_sum]
    congr 1
    rw [smul_smul,
      ← intervalIntegral.integral_smul (𝕜 := ℝ)
        (algebraicActivation m ((n : ℝ) * x - k) * (1 / ((N - 1).factorial : ℝ))),
      ← intervalIntegral.integral_smul (𝕜 := ℝ) (algebraicActivation m ((n : ℝ) * x - k))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [intervalNeuralNetNum_def, intervalNeuralNetDenom_def, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  have hsum_k := Finset.sum_congr rfl htay_k
  rw [hsum_k, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalNeuralNetNum_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul, smul_eq_mul, div_eq_inv_mul]
  ring_nf

/-- High-order pointwise neural network approximation rate:
for $f \in C^N([a, b], E)$ with $N \ge 1$, $m \ge 1$, $\alpha < 1$, $n^{1 - \alpha} > 2$,
$\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$,
$\|A_n(f, x) - f(x)\| \le (1 + 4^m)^{1/(2m)}
\left\{ \sum_{j = 1}^N \frac{\|f_{[a, b]}^{(j)}(x)\|}{j!}
\left[ \frac{2}{n^{\alpha j}} + \frac{(b - a)^j}{2 m (n^{1 - \alpha} - 2)^{2m}} \right] +
\left[ \frac{2 \omega_1(f_{[a, b]}^{(N)}, n^{-\alpha})_{[a, b]}}{N! n^{\alpha N}} +
\frac{\|f_{[a, b]}^{(N)}\|_{\infty, [a, b]} (b - a)^N}{N! m (n^{1 - \alpha} - 2)^{2m}} \right]
\right\}$. -/
theorem norm_intervalNeuralNet_sub_le_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a b α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖intervalNeuralNet m n a b f x - f x‖ ≤
      (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        ((∑ j ∈ Finset.Icc 1 N,
            (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
              (2 / (n : ℝ) ^ (α * (j : ℝ)) +
                (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) +
          (2 * modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
              ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
            supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
              ((N.factorial : ℝ) * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hα1 hn)
  have hpos : 0 < intervalNeuralNetDenom m n a b x :=
    intervalNeuralNetDenom_def m n a b x ▸ sum_algebraicActivation_pos hm n hceil hx
  have hdef : intervalNeuralNet m n a b f x - f x =
      (intervalNeuralNetDenom m n a b x)⁻¹ •
        (intervalNeuralNetNum m n a b f x - intervalNeuralNetDenom m n a b x • f x) := by
    rw [intervalNeuralNet_sub_eq hm n hceil f hx, intervalNeuralNetNum_def,
      intervalNeuralNetDenom_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_sub]
  rw [hdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_eq_one_div]
  have hinv := inv_sum_algebraicActivation_lt hm n hceil hx
  rw [← intervalNeuralNetDenom_def] at hinv
  have hnum_eq := intervalNeuralNetNum_sub_eq_taylor m n hn_pos hN hf hx
  have hpoly_le : ‖∑ j ∈ Finset.Icc 1 N,
        intervalNeuralNetNum m n a b (fun t ↦ (t - x) ^ j) x •
          ((j.factorial : ℝ)⁻¹ • iteratedDerivWithin j f (Icc a b) x)‖ ≤
      ∑ j ∈ Finset.Icc 1 N,
        (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
          (1 / (n : ℝ) ^ (α * (j : ℝ)) +
            (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← div_eq_inv_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (abs_intervalNeuralNetNum_sub_pow_le hm hj1 hα1 hn hx) (by positivity)
  have hrem_le := norm_taylorRemainderSum_le hm hN hα1 hn hf hx
  have hnum_le : ‖intervalNeuralNetNum m n a b f x - intervalNeuralNetDenom m n a b x • f x‖ ≤
      (∑ j ∈ Finset.Icc 1 N,
          (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
            (1 / (n : ℝ) ^ (α * (j : ℝ)) +
              (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) +
        (modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
            ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
          supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
            ((N.factorial : ℝ) * 2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
    rw [hnum_eq]
    exact (norm_add_le _ _).trans (add_le_add hpoly_le hrem_le)
  have h2pos : 0 ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) := by positivity
  have hcomb := (mul_le_mul_of_nonneg_right hinv.le (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hnum_le h2pos)
  refine hcomb.trans_eq ?_
  set c : ℝ := (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ)))
  rw [mul_assoc 2 c]
  have hrhs : c * ((∑ j ∈ Finset.Icc 1 N,
        (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
          (2 / (n : ℝ) ^ (α * (j : ℝ)) +
            (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) +
      (2 * modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
          ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
        supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
          ((N.factorial : ℝ) * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) =
      c * (2 * (∑ j ∈ Finset.Icc 1 N,
          (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
            (1 / (n : ℝ) ^ (α * (j : ℝ)) +
              (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) +
        2 * (modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
            ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
          supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
            ((N.factorial : ℝ) * 2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) := by
    congr 1
    rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · ring
  rw [hrhs, ← mul_add 2]
  ring

/-- High-order pointwise approximation rate at points where $f_{[a, b]}^{(j)}(x_0) = 0$ for
$j = 1, \dots, N$. -/
theorem norm_intervalNeuralNet_sub_le_smooth_of_deriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a b α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b)) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hzero : ∀ j ∈ Finset.Icc 1 N, iteratedDerivWithin j f (Icc a b) x₀ = 0) :
    ‖intervalNeuralNet m n a b f x₀ - f x₀‖ ≤
      (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        (2 * modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
            ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
          supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
            ((N.factorial : ℝ) * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
  have h := norm_intervalNeuralNet_sub_le_smooth hm hN hα1 hn hceil hf hx₀
  have hsum0 : (∑ j ∈ Finset.Icc 1 N,
      (‖iteratedDerivWithin j f (Icc a b) x₀‖ / (j.factorial : ℝ)) *
        (2 / (n : ℝ) ^ (α * (j : ℝ)) +
          (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hzero j hj]
  rwa [hsum0, zero_add] at h

private noncomputable def smoothApproxBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m n N : ℕ) (a b α : ℝ) (f : ℝ → E) : ℝ :=
  (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
    ((∑ j ∈ Finset.Icc 1 N,
        (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
          (2 / (n : ℝ) ^ (α * (j : ℝ)) +
            (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) +
      (2 * modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
          ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
        supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
          ((N.factorial : ℝ) * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))))

private lemma smoothApproxBound_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n N : ℕ} {a b α : ℝ} (hab : a ≤ b) (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α)) (f : ℝ → E) :
    0 ≤ smoothApproxBound m n N a b α f := by
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hden_nn : 0 ≤ (n : ℝ) ^ (1 - α) - 2 := sub_nonneg.mpr hn.le
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 N,
      (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
        (2 / (n : ℝ) ^ (α * (j : ℝ)) +
          (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have := supNormOn_nonneg (iteratedDerivWithin j f (Icc a b)) a b
    positivity
  have hω_nn := modulusOn_nonneg (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α)
  have hM_nn := supNormOn_nonneg (iteratedDerivWithin N f (Icc a b)) a b
  dsimp [smoothApproxBound]
  positivity

/-- High-order uniform neural network approximation rate on $[a, b]$. -/
theorem supNormOn_intervalNeuralNet_sub_le_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a b α : ℝ} (hab : a < b) (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b)) :
    supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
      (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        ((∑ j ∈ Finset.Icc 1 N,
            (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
              (2 / (n : ℝ) ^ (α * (j : ℝ)) +
                (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) +
          (2 * modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
              ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ))) +
            supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
              ((N.factorial : ℝ) * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) := by
  change supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
    smoothApproxBound m n N a b α f
  refine supNormOn_le (smoothApproxBound_nonneg hab.le hn f) fun x hx ↦ ?_
  refine (norm_intervalNeuralNet_sub_le_smooth hm hN hα1 hn hceil hf hx).trans ?_
  dsimp [smoothApproxBound]
  gcongr with j hj
  have hjN : (j : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by
    exact_mod_cast (Finset.mem_Icc.mp hj).2
  have hcont_j : ContinuousOn (iteratedDerivWithin j f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin hjN (uniqueDiffOn_Icc hab)
  exact norm_le_supNormOn hcont_j hx

private lemma tendsto_one_div_rpow_smooth {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ p) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp hrpow

private lemma tendsto_tail_smooth {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α < 1) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α) - 2) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) hrpow
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 * m ≠ 0)).comp hsub
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow).const_mul C

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa using h1.add h2

/-- High-order uniform convergence of $A_n(f)$ to $f$ on $[a, b]$ as $n \to \infty$. -/
theorem tendsto_supNormOn_intervalNeuralNet_sub_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a b α : ℝ} (hab : a < b)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b)
      atTop (𝓝 0) := by
  have hlim_sum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 N,
      (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
        (2 / (n : ℝ) ^ (α * (j : ℝ)) +
          (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))) atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (Finset.Icc 1 N) _ fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have h1 : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) ^ (α * (j : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_rpow_smooth (mul_pos hα0 hj_pos)).const_mul 2
    have h2 : Tendsto
        (fun n : ℕ ↦ (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))
        atTop (𝓝 0) := by
      have ht := tendsto_tail_smooth hm hα1 ((b - a) ^ j / (2 * (m : ℝ)))
      refine ht.congr fun n ↦ ?_
      ring
    have h12 : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) ^ (α * (j : ℝ)) +
        (b - a) ^ j / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) atTop (𝓝 (0 + 0)) :=
      h1.add h2
    let cM : ℝ := supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)
    simpa [cM] using h12.const_mul cM
  have hcont_N : ContinuousOn (iteratedDerivWithin N f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hlim_rem1 : Tendsto
      (fun n : ℕ ↦ 2 * modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) /
        ((N.factorial : ℝ) * (n : ℝ) ^ (α * (N : ℝ)))) atTop (𝓝 0) := by
    have hmod : Tendsto
        (fun n : ℕ ↦ modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α))
        atTop (𝓝 0) :=
      (tendsto_modulusOn_zero hcont_N).comp (tendsto_one_div_rpow_smooth hα0)
    have hpow : Tendsto
        (fun n : ℕ ↦ 2 / (N.factorial : ℝ) * (1 / (n : ℝ) ^ (α * (N : ℝ)))) atTop (𝓝 0) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      simpa using (tendsto_one_div_rpow_smooth (mul_pos hα0 hN_pos)).const_mul
        (2 / (N.factorial : ℝ))
    have hmul : Tendsto (fun n : ℕ ↦
        modulusOn (iteratedDerivWithin N f (Icc a b)) a b (1 / (n : ℝ) ^ α) *
          (2 / (N.factorial : ℝ) * (1 / (n : ℝ) ^ (α * (N : ℝ))))) atTop (𝓝 (0 * 0)) :=
      hmod.mul hpow
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    ring
  have hlim_rem2 : Tendsto
      (fun n : ℕ ↦ supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
        ((N.factorial : ℝ) * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) atTop (𝓝 0) := by
    have ht := tendsto_tail_smooth hm hα1
      (supNormOn (iteratedDerivWithin N f (Icc a b)) a b * (b - a) ^ N /
        ((N.factorial : ℝ) * (m : ℝ)))
    refine ht.congr fun n ↦ ?_
    ring
  have hlim_B : Tendsto (fun n : ℕ ↦ smoothApproxBound m n N a b α f) atTop (𝓝 0) := by
    simpa [smoothApproxBound] using
      (hlim_sum.add (hlim_rem1.add hlim_rem2)).const_mul
        ((1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))))
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ceil_le_floor hab
  have hev_le : ∀ᶠ n : ℕ in atTop,
      supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
        smoothApproxBound m n N a b α f := by
    filter_upwards [hev_rpow, eventually_ge_atTop N₀] with n hn_rpow hn_N₀
    exact supNormOn_intervalNeuralNet_sub_le_smooth hm hN hab hα1 hn_rpow (hN₀ n hn_N₀) hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_B (Eventually.of_forall fun _ ↦ supNormOn_nonneg _ _ _) hev_le

/-- High-order pointwise convergence of $A_n(f, x)$ to $f(x)$ on $[a, b]$ as $n \to \infty$. -/
theorem tendsto_intervalNeuralNet_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a b α : ℝ} (hab : a < b)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    Tendsto (fun n : ℕ ↦ intervalNeuralNet m n a b f x) atTop (𝓝 (f x)) := by
  have hcont : ContinuousOn f (Icc a b) := by
    have h0N : (0 : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by
      exact_mod_cast le_trans (Nat.zero_le 1) hN
    simpa [iteratedDerivWithin_zero] using
      hf.continuousOn_iteratedDerivWithin h0N (uniqueDiffOn_Icc hab)
  exact tendsto_intervalNeuralNet hm hab hα0 hα1 hcont hx

end SmoothApproximation

end Papers.arxiv_2202_07425
