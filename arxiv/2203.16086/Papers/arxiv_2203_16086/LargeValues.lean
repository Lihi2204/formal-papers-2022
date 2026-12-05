module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zikang Dong, Bin Wei, "A note on the large
   values of $|\zeta^{(\ell)}(1+{\rm i}t)|$", arXiv:2203.16086,
   https://arxiv.org/abs/2203.16086. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2203_16086.ResonanceMoments

import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2203_16086.ResonatorSums
import Papers.arxiv_2203_16086.ZetaDerivativeApprox

/-!
# Large Values of $|\zeta^{(\ell)}(1 + \mathrm{i} t)|$

This module combines the Dirichlet approximation `iteratedDeriv_riemannZeta_one_add_I_mul_asymp`
(`\ref{lm521}`), the resonator moment estimates from `ResonanceMoments`, and the divisor-sum
lower bounds `resonatorWeightedSum_div_card_ge` (`\ref{prop531}`) and
`exists_resonatorWeightedSum_div_card_ge_of_powerset` to establish `\eqref{rateM2M1}`, the main
theorem (`\ref{th511}`) on large values of $Z^{(\ell)}(T) = \max_{t \in [T, 2T]}
|\zeta^{(\ell)}(1 + \mathrm{i} t)|$, and the $\ell = 0$ Littlewood specialization from the
introductory remark.

## Main declarations

- `Papers.arxiv_2203_16086.zetaDerivMax_ge_resonatorWeightedSum_div_card_sub`: the resonance
  lower bound $Z^{(\ell)}(T) \ge |\mathcal{M}|^{-1} \mathcal{S}(x; b, \ell) - O((\log_2 T)^\ell)$
  uniformly for $\ell \le (\log T) / (\log_2 T)$ (`\eqref{rateM2M1}`).
- `Papers.arxiv_2203_16086.zetaDerivMax_ge_asymp`: Theorem `\ref{th511}` in explicit uniform
  $\{1 + o(1)\}$ form.
- `Papers.arxiv_2203_16086.forall_eps_eventually_zetaDerivMax_ge`: uniform $\varepsilon$-form of
  Theorem `\ref{th511}`.
- `Papers.arxiv_2203_16086.zetaDerivMax_zero_ge_asymp`: the $\ell = 0$ specialization recovering
  Littlewood's $\Omega(\log_2 T)$ lower bound on $[T, 2T]$.

## Source correspondence

- `main.tex`:
  - Equation `\eqref{rateM2M1}` (lines 439–441):
    `Papers.arxiv_2203_16086.zetaDerivMax_ge_resonatorWeightedSum_div_card_sub`.
  - Theorem `\ref{th511}` (lines 209–212, 442):
    `Papers.arxiv_2203_16086.zetaDerivMax_ge_asymp`,
    `Papers.arxiv_2203_16086.forall_eps_eventually_zetaDerivMax_ge`.
  - Remark (`\ell = 0` specialization of Theorem `\ref{th511}`, lines 213–219):
    `Papers.arxiv_2203_16086.zetaDerivMax_zero_ge_asymp`.

## Formalization Notes

- `main.tex` (line 442): derives the main lower bound directly from
  the bucket Riemann-sum estimate with $J = \lfloor \frac{1}{2} \log_3 T \rfloor$, which only
  controls $\ell \ll J$ via the Riemann sum; repaired for $\ell \ge 30$ using
  `exists_resonatorWeightedSum_div_card_ge_of_powerset` (see `README.md#formalization-notes`).
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2203_16086

/-! ### Ratio Inequality `\eqref{rateM2M1}` -/

section ResonanceRatio

private lemma resonatorWeightedSum_div_card_le {x : ℝ} {b ℓ : ℕ} {T : ℝ}
    (hT : Real.exp 1 ≤ T) (hP : (resonatorModulus x b : ℝ) ≤ Real.sqrt T) :
    resonatorWeightedSum x b ℓ / ((resonatorSet x b).card : ℝ) ≤ 2 * (Real.log T) ^ (ℓ + 1) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have h1_le_T : 1 ≤ T := (Real.one_le_exp zero_le_one).trans hT
  have hlogT_ge1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hlogT_nn : 0 ≤ Real.log T := by linarith
  have hsqrt_le_T : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hcard_pos : (0 : ℝ) < ((resonatorSet x b).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_resonatorSet x b⟩)
  have hharm : (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (k : ℝ)⁻¹) ≤ 2 * Real.log T := by
    have h1 := harmonic_floor_le_one_add_log T h1_le_T
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h1
    simp only [Rat.cast_inv, Rat.cast_natCast] at h1
    linarith
  have hm_le : ∀ m ∈ resonatorSet x b,
      ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) ≤ 2 * (Real.log T) ^ (ℓ + 1) := by
    intro m hm
    have hm_pos : 0 < m := pos_of_mem_resonatorSet hm
    have hm_le_T : (m : ℝ) ≤ T :=
      (Nat.cast_le.mpr (le_resonatorModulus_of_mem_resonatorSet hm)).trans (hP.trans hsqrt_le_T)
    have hsub : m.divisors ⊆ Finset.Icc 1 ⌊T⌋₊ := by
      intro k hk
      rw [Nat.mem_divisors] at hk
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_dvd_of_pos hk.1 hm_pos, Nat.le_floor ?_⟩
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hk.1)).trans hm_le_T
    have hsum1 : ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        div_nonneg (pow_nonneg (Real.log_natCast_nonneg k) ℓ) (Nat.cast_nonneg k)
    have hterm : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊,
        (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) ≤ (Real.log T) ^ ℓ * (k : ℝ)⁻¹ := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
      have hk_le_T : (k : ℝ) ≤ T := (Nat.cast_le.mpr hk.2).trans (Nat.floor_le hT_pos.le)
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hk_pos.le)
      exact pow_le_pow_left₀ (Real.log_natCast_nonneg k) (Real.log_le_log hk_pos hk_le_T) ℓ
    calc ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) := hsum1
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (Real.log T) ^ ℓ * (k : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (Real.log T) ^ ℓ * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (k : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.log T) ^ ℓ * (2 * Real.log T) :=
          mul_le_mul_of_nonneg_left hharm (pow_nonneg hlogT_nn ℓ)
      _ = 2 * (Real.log T) ^ (ℓ + 1) := by ring
  rw [div_le_iff₀ hcard_pos, resonatorWeightedSum_def]
  calc ∑ m ∈ resonatorSet x b, ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ)
      ≤ ∑ _m ∈ resonatorSet x b, (2 * (Real.log T) ^ (ℓ + 1)) := Finset.sum_le_sum hm_le
    _ = 2 * (Real.log T) ^ (ℓ + 1) * ((resonatorSet x b).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma log_le_four_mul_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have hu4 : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
  have hlog4 : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hu]
    ring
  have hle : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos hu4).trans (by linarith)
  linarith

private lemma log_sq_div_self_le_rpow {u : ℝ} (hu : 1 ≤ u) :
    (Real.log u) ^ 2 / u ≤ 16 / u ^ (1 / 2 : ℝ) := by
  have hu_pos : 0 < u := by linarith
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have h4 := log_le_four_mul_rpow_quarter hu_pos
  have hsq : (Real.log u) ^ 2 ≤ 16 * u ^ (1 / 2 : ℝ) := by
    calc (Real.log u) ^ 2 ≤ (4 * u ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn h4 2
      _ = 16 * (u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
      _ = 16 * u ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hu_pos]
          norm_num
  have hu_split : u = u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hu_pos]
    norm_num
  have hsqrt_pos : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  rw [div_le_div_iff₀ hu_pos hsqrt_pos]
  calc (Real.log u) ^ 2 * u ^ (1 / 2 : ℝ)
      ≤ (16 * u ^ (1 / 2 : ℝ)) * u ^ (1 / 2 : ℝ) := by gcongr
    _ = 16 * (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by ring
    _ = 16 * u := by rw [← hu_split]

private lemma resonance_ratio_step
    {T C₀ C₁ C₂ c₀ S mcard M₁ L2_pow Z : ℝ} {M₂ D : ℂ}
    (hT1 : 1 ≤ T) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc₀ : 0 < c₀) (hS_nn : 0 ≤ S) (hmcard_pos : 0 < mcard)
    (hmcard_rpow : mcard ≤ T ^ (1 / 4 : ℝ)) (hT_C1 : (2 * C₁ / c₀) ^ 2 ≤ T)
    (hL2_pow : 1 ≤ L2_pow) (hS_le : S / mcard ≤ 2 * T ^ (5 / 4 : ℝ))
    (hm1 : |M₁ - T * c₀ * mcard| ≤ C₁ * mcard ^ 2 / T)
    (hM2_D : ‖M₂ - D‖ ≤ C₀ * L2_pow * M₁)
    (hD_diag : ‖D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ ≤ C₂ * T ^ (5 / 4 : ℝ) / T * mcard ^ 2)
    (hZ : ‖M₂‖ / M₁ ≤ Z) :
    S / mcard - (C₀ + 4 * C₁ / c₀ + 2 * C₂ / c₀) * L2_pow ≤ Z := by
  have hT_pos : 0 < T := by linarith
  have hm1_half : C₁ * mcard ^ 2 / T ≤ (1 / 2 : ℝ) * T * c₀ * mcard := by
    have hcard_sq : mcard ≤ T ^ (1 / 2 : ℝ) :=
      hmcard_rpow.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    have hT_half_le : 2 * C₁ / c₀ ≤ T ^ (1 / 2 : ℝ) := by
      have h1 : (2 * C₁ / c₀) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (T ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hT_pos.le, Nat.cast_ofNat]
        norm_num
        exact hT_C1
      exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
    have h1 : C₁ * mcard ^ 2 / T = (C₁ / T ^ 2 * mcard) * (T * mcard) := by
      field_simp [hT_pos.ne']
    have h2 : C₁ / T ^ 2 * mcard ≤ (1 / 2 : ℝ) * c₀ := by
      have hT_eq : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
        rw [← Real.rpow_add hT_pos]
        norm_num
      have hT_gt_C1 : 2 * C₁ / c₀ * T ^ (1 / 2 : ℝ) ≤ T ^ (3 / 2 : ℝ) := by
        calc 2 * C₁ / c₀ * T ^ (1 / 2 : ℝ)
            ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by gcongr
          _ = T ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hT_eq
          _ ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      have hT2_ge : C₁ * T ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * c₀ * T ^ 2 := by
        have hT32_le : T ^ (3 / 2 : ℝ) ≤ T ^ 2 := by
          rw [← Real.rpow_natCast T 2, Nat.cast_ofNat]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left (hT_gt_C1.trans hT32_le) hc₀.le
        have heq_l : c₀ * (2 * C₁ / c₀ * T ^ (1 / 2 : ℝ)) = 2 * C₁ * T ^ (1 / 2 : ℝ) := by
          field_simp [hc₀.ne']
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hT_pos)]
      calc C₁ * mcard ≤ C₁ * T ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ (1 / 2 : ℝ) * c₀ * T ^ 2 := hT2_ge
    rw [h1]
    calc (C₁ / T ^ 2 * mcard) * (T * mcard)
        ≤ ((1 / 2 : ℝ) * c₀) * (T * mcard) := by gcongr
      _ = (1 / 2 : ℝ) * T * c₀ * mcard := by ring
  have hm1_lower : (1 / 2 : ℝ) * T * c₀ * mcard ≤ M₁ := by
    have habs := (abs_le.mp hm1).1
    linarith
  have hm1_pos : 0 < M₁ := by
    have : 0 < (1 / 2 : ℝ) * T * c₀ * mcard := by positivity
    linarith
  have hterm1 : |M₁ - T * c₀ * mcard| * (S / mcard) / M₁ ≤ 4 * C₁ / c₀ := by
    have hnum_le : |M₁ - T * c₀ * mcard| * (S / mcard) ≤
        (C₁ * mcard ^ 2 / T) * (2 * T ^ (5 / 4 : ℝ)) :=
      mul_le_mul hm1 hS_le (div_nonneg hS_nn hmcard_pos.le) (by positivity)
    have hpow_le : mcard * T ^ (1 / 4 : ℝ) ≤ T := by
      have h12 : T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hT_pos]
        norm_num
      have hle_T : T ^ (1 / 2 : ℝ) ≤ T :=
        (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)).trans_eq (Real.rpow_one T)
      calc mcard * T ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by gcongr
        _ = T ^ (1 / 2 : ℝ) := h12
        _ ≤ T := hle_T
    have hT_split : T ^ (5 / 4 : ℝ) = T * T ^ (1 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hT_pos, Real.rpow_one]
    rw [div_le_iff₀ hm1_pos]
    calc |M₁ - T * c₀ * mcard| * (S / mcard)
        ≤ (C₁ * mcard ^ 2 / T) * (2 * T ^ (5 / 4 : ℝ)) := hnum_le
      _ = 2 * C₁ * (mcard * T ^ (1 / 4 : ℝ)) * mcard := by
          rw [hT_split]
          field_simp [hT_pos.ne']
      _ ≤ 2 * C₁ * T * mcard := by gcongr
      _ = (4 * C₁ / c₀) * ((1 / 2 : ℝ) * T * c₀ * mcard) := by
          field_simp [hc₀.ne']
          ring
      _ ≤ (4 * C₁ / c₀) * M₁ := by gcongr
  have hterm2 : ‖D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ / M₁ ≤ 2 * C₂ / c₀ := by
    have hpow_le : T ^ (5 / 4 : ℝ) * mcard ≤ T ^ 2 := by
      have h32 : T ^ (5 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hT_pos]
        norm_num
      have h32_le : T ^ (3 / 2 : ℝ) ≤ T ^ 2 := by
        rw [← Real.rpow_natCast T 2, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      calc T ^ (5 / 4 : ℝ) * mcard ≤ T ^ (5 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by gcongr
        _ = T ^ (3 / 2 : ℝ) := h32
        _ ≤ T ^ 2 := h32_le
    rw [div_le_iff₀ hm1_pos]
    calc ‖D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖
        ≤ C₂ * T ^ (5 / 4 : ℝ) / T * mcard ^ 2 := hD_diag
      _ = C₂ * (T ^ (5 / 4 : ℝ) * mcard) * mcard / T := by ring
      _ ≤ C₂ * T ^ 2 * mcard / T := by gcongr
      _ = C₂ * T * mcard := by field_simp [hT_pos.ne']
      _ = (2 * C₂ / c₀) * ((1 / 2 : ℝ) * T * c₀ * mcard) := by field_simp [hc₀.ne']
      _ ≤ (2 * C₂ / c₀) * M₁ := by gcongr
  have hdiag_norm : T * c₀ * S = ‖(T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hT_pos, abs_of_pos hc₀, abs_of_nonneg hS_nn]
  have hdiff_M2 : T * c₀ * S - ‖M₂‖ ≤ ‖M₂ - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ := by
    rw [hdiag_norm]
    have h := norm_sub_norm_le ((T : ℂ) * (c₀ : ℂ) * (S : ℂ)) M₂
    rw [norm_sub_rev] at h
    exact h
  have hkey : M₁ * (S / mcard - ‖M₂‖ / M₁) =
      (M₁ - T * c₀ * mcard) * (S / mcard) + (T * c₀ * S - ‖M₂‖) := by
    field_simp [hmcard_pos.ne', hm1_pos.ne']
    ring
  have hnum : M₁ * (S / mcard - ‖M₂‖ / M₁) ≤
      |M₁ - T * c₀ * mcard| * (S / mcard) + ‖M₂ - D‖ +
        ‖D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ := by
    rw [hkey]
    have h1 : (M₁ - T * c₀ * mcard) * (S / mcard) ≤ |M₁ - T * c₀ * mcard| * (S / mcard) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg hS_nn hmcard_pos.le)
    have h2 : ‖M₂ - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ ≤
        ‖M₂ - D‖ + ‖D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (M₂ - D) (D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ))
    linarith
  have hdiv : S / mcard - ‖M₂‖ / M₁ ≤
      |M₁ - T * c₀ * mcard| * (S / mcard) / M₁ + ‖M₂ - D‖ / M₁ +
        ‖D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ / M₁ := by
    rw [← add_div, ← add_div]
    exact (le_div_iff₀ hm1_pos).mpr ((mul_comm _ M₁).trans_le hnum)
  have hM2_div : ‖M₂ - D‖ / M₁ ≤ C₀ * L2_pow := (div_le_iff₀ hm1_pos).mpr hM2_D
  have hdiff_bound : S / mcard - ‖M₂‖ / M₁ ≤ (C₀ + 4 * C₁ / c₀ + 2 * C₂ / c₀) * L2_pow := by
    calc S / mcard - ‖M₂‖ / M₁
        ≤ |M₁ - T * c₀ * mcard| * (S / mcard) / M₁ + ‖M₂ - D‖ / M₁ +
            ‖D - (T : ℂ) * (c₀ : ℂ) * (S : ℂ)‖ / M₁ := hdiv
      _ ≤ 4 * C₁ / c₀ + C₀ * L2_pow + 2 * C₂ / c₀ :=
          add_le_add (add_le_add hterm1 hM2_div) hterm2
      _ ≤ (4 * C₁ / c₀) * L2_pow + C₀ * L2_pow + (2 * C₂ / c₀) * L2_pow := by
          have hc1 : 4 * C₁ / c₀ ≤ (4 * C₁ / c₀) * L2_pow :=
            le_mul_of_one_le_right (by positivity) hL2_pow
          have hc2 : 2 * C₂ / c₀ ≤ (2 * C₂ / c₀) * L2_pow :=
            le_mul_of_one_le_right (by positivity) hL2_pow
          linarith
      _ = (C₀ + 4 * C₁ / c₀ + 2 * C₂ / c₀) * L2_pow := by ring
  linarith

/-- Resonance ratio lower bound at $x(T) = \mathrm{resonatorParamX}(T)$ and
$b(T) = \mathrm{resonatorParamB}(T)$: there exists $C > 0$ such that for all sufficiently large
$T$ and all $\ell \in \mathbb{N}$ with $\ell \le (\log T) / (\log_2 T)$,
$|\mathcal{M}(x(T), b(T))|^{-1} \mathcal{S}(x(T); b(T), \ell) - C (\log_2 T)^\ell \le
Z^{(\ell)}(T)$. -/
theorem zetaDerivMax_ge_resonatorWeightedSum_div_card_sub :
    ∃ C > (0 : ℝ), ∀ᶠ T in atTop, ∀ ℓ : ℕ,
      (ℓ : ℝ) ≤ Real.log T / Real.log (Real.log T) →
      resonatorWeightedSum (resonatorParamX T) (resonatorParamB T) ℓ /
          ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ) -
        C * (Real.log (Real.log T)) ^ ℓ ≤ zetaDerivMax ℓ T := by
  obtain ⟨C₀, hC₀_pos, hzeta⟩ := iteratedDeriv_riemannZeta_one_add_I_mul_asymp
  obtain ⟨C₁, hC₁_pos, hm1⟩ := abs_resonatorMomentOne_sub_le
  obtain ⟨C₂, hC₂_pos, hdir⟩ := norm_dirichletPolyMoment_sub_diagonal_le
  set c₀ : ℝ := (resonanceWeightFourier 0).re
  have hc₀_pos : 0 < c₀ := resonanceWeightFourier_zero_re_pos
  have hf0_eq : resonanceWeightFourier 0 = (c₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using resonanceWeightFourier_zero_im_eq_zero
  refine ⟨C₀ + 4 * C₁ / c₀ + 2 * C₂ / c₀, by positivity, ?_⟩
  have hT_big : ∀ᶠ T in atTop,
      Real.exp (Real.exp 10) ≤ T ∧ (2 * C₁ / c₀) ^ 2 ≤ T :=
    (eventually_ge_atTop (Real.exp (Real.exp 10))).and
      (eventually_ge_atTop ((2 * C₁ / c₀) ^ 2))
  filter_upwards [hT_big, hzeta, hm1, hdir, resonatorModulus_le_sqrt, resonatorSet_card_le_rpow]
    with T ⟨hT_exp10, hT_C1⟩ hzetaT hm1T hdirT hP hcard_rpow ℓ hℓ
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_exp10
  have he10_ge : (20000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2.71 : ℝ) ^ (10 : ℕ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
    norm_num at h1
    linarith
  have hlogT_ge_exp10 : Real.exp 10 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT_exp10
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 10) hlogT_ge_exp10
  have hlog2T_ge10 : 10 ≤ Real.log (Real.log T) :=
    (Real.le_log_iff_exp_le hlogT_pos).mpr hlogT_ge_exp10
  have hlog2T_ge1 : 1 ≤ Real.log (Real.log T) := by linarith
  have hlog2T_pos : 0 < Real.log (Real.log T) := by linarith
  have hT_ge1 : 1 ≤ T := (Real.one_le_exp (Real.exp_pos 10).le).trans hT_exp10
  have hT_ge_e1 : Real.exp 1 ≤ T :=
    (Real.exp_le_exp.mpr (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10)])).trans
      hT_exp10
  have hlog_le_quarter : Real.log T ≤ T ^ (1 / 4 : ℝ) := by
    have hu8 : 0 < T ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hT_pos _
    have hlog8 : Real.log T = 8 * Real.log (T ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hT_pos]
      ring
    have hle8 : Real.log (T ^ (1 / 8 : ℝ)) ≤ T ^ (1 / 8 : ℝ) :=
      (Real.log_le_sub_one_of_pos hu8).trans (by linarith)
    have hge8 : 8 ≤ T ^ (1 / 8 : ℝ) := by
      have hexp : Real.exp 10 ≤ T ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hT14 : T ^ (1 / 4 : ℝ) = T ^ (1 / 8 : ℝ) * T ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hT_pos]
      norm_num
    nlinarith
  have hlog_pow_le_T : (Real.log T) ^ ℓ ≤ T := by
    rw [← Real.rpow_natCast (Real.log T) ℓ, Real.rpow_def_of_pos hlogT_pos]
    have hmul : (ℓ : ℝ) * Real.log (Real.log T) ≤ Real.log T :=
      (le_div_iff₀ hlog2T_pos).mp hℓ
    calc Real.exp (Real.log (Real.log T) * (ℓ : ℝ))
        ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr (by linarith)
      _ = T := Real.exp_log hT_pos
  have hlog_pow1_le : (Real.log T) ^ (ℓ + 1) ≤ T ^ (5 / 4 : ℝ) := by
    rw [pow_succ, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hT_pos, Real.rpow_one]
    exact mul_le_mul hlog_pow_le_T hlog_le_quarter hlogT_pos.le hT_pos.le
  have hcard_pos :
      (0 : ℝ) < ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_resonatorSet _ _⟩)
  have hS_le : resonatorWeightedSum (resonatorParamX T) (resonatorParamB T) ℓ /
        ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ) ≤
      2 * T ^ (5 / 4 : ℝ) := by
    calc resonatorWeightedSum (resonatorParamX T) (resonatorParamB T) ℓ /
            ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ)
        ≤ 2 * (Real.log T) ^ (ℓ + 1) := resonatorWeightedSum_div_card_le hT_ge_e1 hP
      _ ≤ 2 * T ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_left hlog_pow1_le (by norm_num)
  have hM2_D : ‖resonatorMomentTwo (resonatorParamX T) (resonatorParamB T) ℓ T -
        dirichletPolyMoment (resonatorParamX T) (resonatorParamB T) ℓ T‖ ≤
      C₀ * (Real.log (Real.log T)) ^ ℓ *
        resonatorMomentOne (resonatorParamX T) (resonatorParamB T) T := by
    refine norm_resonatorMomentTwo_sub_dirichletPolyMoment_le hT_pos fun t ht ↦ ?_
    simpa only [← zetaDirichletApprox_def] using hzetaT ℓ t hℓ ht
  have hD_diag : ‖dirichletPolyMoment (resonatorParamX T) (resonatorParamB T) ℓ T -
        (T : ℂ) * (c₀ : ℂ) *
          (resonatorWeightedSum (resonatorParamX T) (resonatorParamB T) ℓ : ℂ)‖ ≤
      C₂ * T ^ (5 / 4 : ℝ) / T *
        ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ) ^ 2 := by
    have hdiag := hdirT ℓ
    rw [hf0_eq] at hdiag
    refine hdiag.trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_pow1_le hC₂_pos.le) hT_pos.le)
      (sq_nonneg _)
  exact resonance_ratio_step hT_ge1 hC₁_pos.le hC₂_pos.le hc₀_pos
    (resonatorWeightedSum_nonneg _ _ _) hcard_pos hcard_rpow hT_C1 (one_le_pow₀ hlog2T_ge1)
    hS_le hm1T hM2_D hD_diag (norm_resonatorMomentTwo_div_resonatorMomentOne_le_zetaDerivMax hT_pos)

end ResonanceRatio

/-! ### Main Theorem `\ref{th511}` and Littlewood $\ell = 0$ Specialization -/

section MainTheorem

private lemma one_sub_mul_le_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow ha0 ha1 n
    have hprod_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    rw [pow_succ']
    have hstep : 1 - ((n : ℝ) + 1) * a ≤ (1 - a) * (1 - (n : ℝ) * a) := by
      have hsq : 0 ≤ (n : ℝ) * a ^ 2 := by positivity
      linarith
    calc 1 - ((n + 1 : ℕ) : ℝ) * a = 1 - ((n : ℝ) + 1) * a := by push_cast; ring
      _ ≤ (1 - a) * (1 - (n : ℝ) * a) := hstep
      _ ≤ (1 - a) * (1 - a) ^ n := mul_le_mul_of_nonneg_left ih hprod_nn

private lemma tendsto_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma tendsto_log_sq_div_self_atTop :
    Tendsto (fun u : ℝ ↦ (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ (16 : ℝ) / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (pow_nonneg (Real.log_nonneg hu) 2) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact log_sq_div_self_le_rpow hu

private lemma tendsto_log_add_div_self_atTop (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun u : ℝ ↦ (Real.log u + c) / u) atTop (𝓝 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ (4 + c) / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (add_nonneg (Real.log_nonneg hu) hc) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    have hsqrt_pos : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have hu14 : u ^ (1 / 4 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
    have h1_le : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu (by norm_num)
    have hlog_le : Real.log u + c ≤ (4 + c) * u ^ (1 / 2 : ℝ) := by
      have h4 := log_le_four_mul_rpow_quarter hu_pos
      nlinarith
    have hu_split : u = u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hu_pos]
      norm_num
    rw [div_le_div_iff₀ hu_pos hsqrt_pos]
    calc (Real.log u + c) * u ^ (1 / 2 : ℝ)
        ≤ (4 + c) * u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by gcongr
      _ = (4 + c) * u := by rw [mul_assoc, ← hu_split]

private lemma tendsto_resonatorParamX : Tendsto resonatorParamX atTop atTop := by
  have hll : Tendsto (fun T : ℝ ↦ (Real.log (Real.log T)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_log_atTop
  refine tendsto_atTop_mono' atTop ?_ hll
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 24))] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL_ge : Real.exp 24 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hL_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 24) hL_ge
  have hL2_ge : 24 ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hL_pos).mpr hL_ge
  have hL2_pos : 0 < Real.log (Real.log T) := by linarith
  set L : ℝ := Real.log T
  set L₂ : ℝ := Real.log L
  set u : ℝ := L ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hL_pos _
  have hu4 : u ^ 4 = L := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    norm_num
  have hu_ge : 192 ≤ u := by
    have h6 : Real.exp 6 ≤ u := by
      dsimp only [u]
      rw [Real.rpow_def_of_pos hL_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have h27 : (2.71 : ℝ) ^ (6 : ℕ) ≤ Real.exp 6 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
    norm_num at h27
    linarith
  have hL2_le : L₂ ≤ 4 * u := log_le_four_mul_rpow_quarter hL_pos
  have hL2_cubed : 3 * L₂ ^ 3 ≤ L := by
    calc 3 * L₂ ^ 3 ≤ 3 * (4 * u) ^ 3 := by gcongr
      _ = 192 * u ^ 3 := by ring
      _ ≤ u * u ^ 3 := by gcongr
      _ = L := by rw [← pow_succ', hu4]
  rw [resonatorParamX_def, le_div_iff₀ (by linarith)]
  calc L₂ ^ 2 * (3 * L₂) = 3 * L₂ ^ 3 := by ring
    _ ≤ L := hL2_cubed

private lemma zetaDerivMax_ge_asymp_small
    {L₂ L₃ x : ℝ} {b ℓ : ℕ} {C_P C_R S_div Z : ℝ}
    (hC_P_pos : 0 < C_P) (hC_R_pos : 0 < C_R) (hL3_eq : L₃ = Real.log L₂)
    (hL2_256 : 256 ≤ L₂) (hL3 : 4 ≤ L₃) (hb_ge_half : L₂ / 2 ≤ (b : ℝ))
    (hlogx_eq : Real.log x = L₂ - (L₃ + Real.log 3))
    (hlogx_ge_half : L₂ / 2 ≤ Real.log x) (hlogx_le_L2 : Real.log x ≤ L₂)
    (hCP_err : C_P * (4 / L₃ + 2 * L₃ ^ 2 / L₂) ≤ 1)
    (hS_prop : ∀ J : ℕ, 1 ≤ J →
      (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
          (1 - C_P * (1 / (J : ℝ) + (J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
            (J : ℝ) ^ 2 / Real.log x)) * (Real.log x) ^ (ℓ + 1) ≤ S_div)
    (hrat : S_div - C_R * L₂ ^ ℓ ≤ Z) (hℓ_small : ℓ ≤ 29) :
    (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) *
        (1 - (C_P * (4 / L₃ + 2 * L₃ ^ 2 / L₂) +
          30 * ((L₃ + Real.log 3) / L₂) +
          30 * C_R / (Real.exp Real.eulerMascheroniConstant * L₂))) ≤ Z := by
  have hL2_pos : 0 < L₂ := by linarith
  have hL3_pos : 0 < L₃ := by linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_le : Real.log (Real.log x) ≤ L₃ := by
    rw [hL3_eq]
    exact Real.log_le_log hlogx_pos hlogx_le_L2
  have hloglogx_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  set J : ℕ := ⌊(1 / 2 : ℝ) * L₃⌋₊
  have hJ1 : 1 ≤ J := Nat.floor_pos.mpr (by linarith)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hJ_le : (J : ℝ) ≤ (1 / 2 : ℝ) * L₃ := Nat.floor_le (by positivity)
  have hJ_ge : (1 / 4 : ℝ) * L₃ ≤ (J : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * L₃)
    linarith
  have herr1 : 1 / (J : ℝ) ≤ 4 / L₃ := by
    rw [div_le_div_iff₀ hJ_pos hL3_pos]
    linarith
  have herr2 : (J : ℝ) * Real.log (Real.log x) / (b : ℝ) ≤ L₃ ^ 2 / L₂ := by
    calc (J : ℝ) * Real.log (Real.log x) / (b : ℝ)
        ≤ ((1 / 2 : ℝ) * L₃ * L₃) / (L₂ / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul hJ_le hloglogx_le hloglogx_nn (by positivity))
            (by positivity) hb_ge_half
      _ = L₃ ^ 2 / L₂ := by ring
  have herr3 : (J : ℝ) ^ 2 / Real.log x ≤ L₃ ^ 2 / L₂ := by
    calc (J : ℝ) ^ 2 / Real.log x
        ≤ ((1 / 2 : ℝ) * L₃) ^ 2 / (L₂ / 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hJ_pos.le hJ_le 2)
            (by positivity) hlogx_ge_half
      _ = (1 / 2 : ℝ) * (L₃ ^ 2 / L₂) := by ring
      _ ≤ L₃ ^ 2 / L₂ := by
          have hnn : 0 ≤ L₃ ^ 2 / L₂ := by positivity
          linarith
  set err_x : ℝ := 1 / (J : ℝ) + (J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
    (J : ℝ) ^ 2 / Real.log x
  have herr_x_le : err_x ≤ 4 / L₃ + 2 * L₃ ^ 2 / L₂ := by
    calc err_x = 1 / (J : ℝ) + (J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
          (J : ℝ) ^ 2 / Real.log x := rfl
      _ ≤ 4 / L₃ + L₃ ^ 2 / L₂ + L₃ ^ 2 / L₂ := add_le_add (add_le_add herr1 herr2) herr3
      _ = 4 / L₃ + 2 * L₃ ^ 2 / L₂ := by ring
  have hCP_err_x_le1 : C_P * err_x ≤ 1 :=
    (mul_le_mul_of_nonneg_left herr_x_le hC_P_pos.le).trans hCP_err
  set η : ℝ := (L₃ + Real.log 3) / L₂
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := (div_le_one hL2_pos).mpr (by linarith)
  have hlogx_fac : Real.log x = L₂ * (1 - η) := by
    dsimp only [η]
    rw [hlogx_eq]
    field_simp [hL2_pos.ne']
  have hpow_η : 1 - 30 * η ≤ (1 - η) ^ (ℓ + 1) := by
    have hbern := one_sub_mul_le_one_sub_pow hη0 hη1 (ℓ + 1)
    have hℓ30 : ((ℓ + 1 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast (by omega : ℓ + 1 ≤ 30)
    have hmul : ((ℓ + 1 : ℕ) : ℝ) * η ≤ 30 * η := mul_le_mul_of_nonneg_right hℓ30 hη0
    linarith
  have hlogx_pow_ge : L₂ ^ (ℓ + 1) * (1 - 30 * η) ≤ (Real.log x) ^ (ℓ + 1) := by
    rw [hlogx_fac, mul_pow]
    exact mul_le_mul_of_nonneg_left hpow_η (pow_nonneg hL2_pos.le _)
  have herr_nn : 0 ≤ err_x := by
    dsimp only [err_x]
    positivity
  have hprod_ge : 1 - (C_P * err_x + 30 * η) ≤ (1 - C_P * err_x) * (1 - 30 * η) := by
    have hnn : 0 ≤ (C_P * err_x) * (30 * η) := by positivity
    nlinarith
  have hcoeff_nn : 0 ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
      (1 - C_P * err_x) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hCP_err_x_le1)
  have hS_lower1 : (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
        L₂ ^ (ℓ + 1) * (1 - (C_P * err_x + 30 * η)) ≤ S_div := by
    calc (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
          L₂ ^ (ℓ + 1) * (1 - (C_P * err_x + 30 * η))
        ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
            L₂ ^ (ℓ + 1) * ((1 - C_P * err_x) * (1 - 30 * η)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (1 - C_P * err_x) *
            (L₂ ^ (ℓ + 1) * (1 - 30 * η)) := by ring
      _ ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (1 - C_P * err_x) *
            (Real.log x) ^ (ℓ + 1) :=
          mul_le_mul_of_nonneg_left hlogx_pow_ge hcoeff_nn
      _ ≤ S_div := hS_prop J hJ1
  have hCR_rewrite : C_R * L₂ ^ ℓ =
      (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) *
        (((ℓ : ℝ) + 1) * C_R / (Real.exp Real.eulerMascheroniConstant * L₂)) := by
    have hL2_ne : L₂ ≠ 0 := hL2_pos.ne'
    have hexp_ne : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
    have hℓ1_ne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hL2_ne, hexp_ne, hℓ1_ne]
  have hCR_le_30 : ((ℓ : ℝ) + 1) * C_R / (Real.exp Real.eulerMascheroniConstant * L₂) ≤
      30 * C_R / (Real.exp Real.eulerMascheroniConstant * L₂) := by
    have hℓ30 : (ℓ : ℝ) + 1 ≤ 30 := by exact_mod_cast (by omega : ℓ + 1 ≤ 30)
    gcongr
  have hδ_ge : C_P * err_x + 30 * η +
      ((ℓ : ℝ) + 1) * C_R / (Real.exp Real.eulerMascheroniConstant * L₂) ≤
      C_P * (4 / L₃ + 2 * L₃ ^ 2 / L₂) + 30 * ((L₃ + Real.log 3) / L₂) +
        30 * C_R / (Real.exp Real.eulerMascheroniConstant * L₂) := by
    have h1 : C_P * err_x ≤ C_P * (4 / L₃ + 2 * L₃ ^ 2 / L₂) :=
      mul_le_mul_of_nonneg_left herr_x_le hC_P_pos.le
    dsimp only [η]
    linarith
  calc (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) *
        (1 - (C_P * (4 / L₃ + 2 * L₃ ^ 2 / L₂) + 30 * ((L₃ + Real.log 3) / L₂) +
          30 * C_R / (Real.exp Real.eulerMascheroniConstant * L₂)))
      ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) *
          (1 - (C_P * err_x + 30 * η +
            ((ℓ : ℝ) + 1) * C_R / (Real.exp Real.eulerMascheroniConstant * L₂))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) *
          (1 - (C_P * err_x + 30 * η)) - C_R * L₂ ^ ℓ := by
        rw [hCR_rewrite]
        ring
    _ ≤ S_div - C_R * L₂ ^ ℓ := sub_le_sub_right hS_lower1 _
    _ ≤ Z := hrat

private lemma zetaDerivMax_ge_asymp_large
    {L₂ x : ℝ} {b ℓ : ℕ} {B₀ C_R δ_T S_div Z : ℝ}
    (hB₀_pos : 0 < B₀) (hCR_le : C_R ≤ L₂) (hB0_pow : (8 * B₀ + 4) ^ 4 ≤ L₂)
    (hx_exp600 : Real.exp 600 ≤ x) (hb_ge_half : L₂ / 2 ≤ (b : ℝ))
    (hlogx_ge_34 : (3 / 4 : ℝ) * L₂ ≤ Real.log x) (hlogx_le_L2 : Real.log x ≤ L₂)
    (hL2_256 : 256 ≤ L₂) (hδ_nn : 0 ≤ δ_T)
    (hpow : B₀ * Real.log (Real.log x) ≤ (b : ℝ) → (4 : ℝ) ≤ x ^ (1 / 3 : ℝ) →
      (1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
          ((1 / 4 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (((4 : ℕ) : ℝ) / 2 * Real.log x) ^ ℓ ≤
        S_div)
    (hrat : S_div - C_R * L₂ ^ ℓ ≤ Z) (hℓ30 : 30 ≤ ℓ) :
    (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) * (1 - δ_T) ≤ Z := by
  have hL2_pos : 0 < L₂ := by linarith
  have hx_pos : 0 < x := (Real.exp_pos 600).trans_le hx_exp600
  have hlogx_pos : 0 < Real.log x := by linarith
  have hB_le_b : B₀ * Real.log (Real.log x) ≤ (b : ℝ) := by
    have h8B0_le : 8 * B₀ ≤ L₂ ^ (1 / 4 : ℝ) := by
      have h1 : (8 * B₀) ^ (4 : ℕ) ≤ (L₂ ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (L₂ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hL2_pos.le]
        norm_num
        have hp4 : (8 * B₀) ^ 4 ≤ (8 * B₀ + 4) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        exact hp4.trans hB0_pow
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hL2_pos.le _) h1
    have hL2_34_ge : 8 * B₀ ≤ L₂ ^ (3 / 4 : ℝ) :=
      h8B0_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hL2_split : L₂ = L₂ ^ (3 / 4 : ℝ) * L₂ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hL2_pos]
      norm_num
    have hL3_le : Real.log (Real.log x) ≤ 4 * L₂ ^ (1 / 4 : ℝ) :=
      (Real.log_le_log hlogx_pos hlogx_le_L2).trans (log_le_four_mul_rpow_quarter hL2_pos)
    calc B₀ * Real.log (Real.log x) ≤ B₀ * (4 * L₂ ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL3_le hB₀_pos.le
      _ = (1 / 2 : ℝ) * (8 * B₀) * L₂ ^ (1 / 4 : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * L₂ ^ (3 / 4 : ℝ) * L₂ ^ (1 / 4 : ℝ) := by gcongr
      _ = L₂ / 2 := by rw [mul_assoc, ← hL2_split]; ring
      _ ≤ (b : ℝ) := hb_ge_half
  have hr_le : (4 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have hx64 : (64 : ℝ) ≤ x :=
      (by linarith [Real.add_one_le_exp 600] : (64 : ℝ) ≤ Real.exp 600).trans hx_exp600
    have hpow3 : (4 : ℝ) ^ (3 : ℕ) ≤ (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx_pos.le]
      norm_num
      exact hx64
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hx_pos.le _) hpow3
  have hpow' := hpow hB_le_b hr_le
  set A : ℝ := (3 * Real.exp Real.eulerMascheroniConstant / 196608) *
    (3 / 2 : ℝ) ^ ℓ * L₂ ^ (ℓ + 1)
  have hA_le : A ≤ S_div := by
    have hfact4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    have h4div : (((4 : ℕ) : ℝ) / 2) = 2 := by norm_num
    have hstep : A ≤ (1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
        ((1 / 4 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (((4 : ℕ) : ℝ) / 2 * Real.log x) ^ ℓ := by
      rw [hfact4, h4div]
      have hlog_pow : ((3 / 4 : ℝ) * L₂) ^ (ℓ + 1) ≤ (Real.log x) ^ (ℓ + 1) :=
        pow_le_pow_left₀ (by positivity) hlogx_ge_34 (ℓ + 1)
      have heq_lhs : A = ((1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant *
            ((1 / 4 : ℝ) ^ 4 / 24) * (2 : ℝ) ^ ℓ) * ((3 / 4 : ℝ) * L₂) ^ (ℓ + 1) := by
        dsimp only [A]
        rw [show (3 / 2 : ℝ) = 2 * (3 / 4 : ℝ) by norm_num, mul_pow, mul_pow, pow_succ']
        ring
      have heq_rhs : (1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
            ((1 / 4 : ℝ) ^ 4 / 24) * (2 * Real.log x) ^ ℓ =
          ((1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant *
            ((1 / 4 : ℝ) ^ 4 / 24) * (2 : ℝ) ^ ℓ) * (Real.log x) ^ (ℓ + 1) := by
        rw [mul_pow, pow_succ']
        ring
      rw [heq_lhs, heq_rhs]
      exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    exact hstep.trans hpow'
  have hnum_ge : (393216 : ℝ) ≤ 3 * (3 / 2 : ℝ) ^ ℓ := by
    have h30_bound : (393216 : ℝ) ≤ 3 * (3 / 2 : ℝ) ^ (30 : ℕ) := by norm_num
    have hpow_mono : (3 / 2 : ℝ) ^ (30 : ℕ) ≤ (3 / 2 : ℝ) ^ ℓ :=
      pow_le_pow_right₀ (by norm_num) hℓ30
    linarith
  have hexp_ge1 : 1 ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hA_half_ge_L2 : L₂ ^ (ℓ + 1) ≤ A / 2 := by
    have hc_ge1 : 1 ≤ 3 * Real.exp Real.eulerMascheroniConstant * (3 / 2 : ℝ) ^ ℓ / 393216 := by
      rw [one_le_div (by norm_num)]
      calc (393216 : ℝ) ≤ 3 * (3 / 2 : ℝ) ^ ℓ := hnum_ge
        _ = 3 * 1 * (3 / 2 : ℝ) ^ ℓ := by ring
        _ ≤ 3 * Real.exp Real.eulerMascheroniConstant * (3 / 2 : ℝ) ^ ℓ := by gcongr
    calc L₂ ^ (ℓ + 1) = 1 * L₂ ^ (ℓ + 1) := (one_mul _).symm
      _ ≤ (3 * Real.exp Real.eulerMascheroniConstant * (3 / 2 : ℝ) ^ ℓ / 393216) *
            L₂ ^ (ℓ + 1) := by gcongr
      _ = A / 2 := by dsimp only [A]; ring
  have hCR_half : C_R * L₂ ^ ℓ ≤ A / 2 := by
    calc C_R * L₂ ^ ℓ ≤ L₂ * L₂ ^ ℓ := by gcongr
      _ = L₂ ^ (ℓ + 1) := (pow_succ' _ _).symm
      _ ≤ A / 2 := hA_half_ge_L2
  have hmain_half : (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) ≤
      A / 2 := by
    have hc_ge1 : 1 ≤ 3 * ((ℓ : ℝ) + 1) * (3 / 2 : ℝ) ^ ℓ / 393216 := by
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
      rw [one_le_div (by norm_num)]
      calc (393216 : ℝ) ≤ 3 * (3 / 2 : ℝ) ^ ℓ := hnum_ge
        _ = 3 * 1 * (3 / 2 : ℝ) ^ ℓ := by ring
        _ ≤ 3 * ((ℓ : ℝ) + 1) * (3 / 2 : ℝ) ^ ℓ := by gcongr
    have heq_A2 : A / 2 = (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) *
        (3 * ((ℓ : ℝ) + 1) * (3 / 2 : ℝ) ^ ℓ / 393216) := by
      have hℓ1_ne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [A]
      field_simp [hℓ1_ne]
      norm_num
    rw [heq_A2]
    exact le_mul_of_one_le_right (by positivity) hc_ge1
  calc (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) * (1 - δ_T)
      ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * L₂ ^ (ℓ + 1) := mul_one _
    _ ≤ A / 2 := hmain_half
    _ ≤ A - C_R * L₂ ^ ℓ := by linarith
    _ ≤ S_div - C_R * L₂ ^ ℓ := by linarith
    _ ≤ Z := hrat

/-- Asymptotic lower bound on $Z^{(\ell)}(T)$: there exists $\delta : \mathbb{R} \to \mathbb{R}$
with $\delta(T) \to 0$ as $T \to \infty$ such that for all sufficiently large $T$ and all
$\ell \in \mathbb{N}$ with $\ell \le (\log T) / (\log_2 T)$,
$$Z^{(\ell)}(T) \ge \frac{e^\gamma}{\ell + 1} (\log_2 T)^{\ell + 1} (1 - \delta(T)).$$ -/
theorem zetaDerivMax_ge_asymp :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ T in atTop, ∀ ℓ : ℕ,
      (ℓ : ℝ) ≤ Real.log T / Real.log (Real.log T) →
      (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
          (Real.log (Real.log T)) ^ (ℓ + 1) * (1 - δ T) ≤
        zetaDerivMax ℓ T := by
  obtain ⟨C_R, hC_R_pos, hratio⟩ := zetaDerivMax_ge_resonatorWeightedSum_div_card_sub
  obtain ⟨C_P, hC_P_pos, hprop⟩ := resonatorWeightedSum_div_card_ge
  obtain ⟨X₀, hX₀_ge, B₀, hB₀_pos, hpowerset⟩ :=
    exists_resonatorWeightedSum_div_card_ge_of_powerset
  let δ : ℝ → ℝ := fun T ↦
    C_P * (4 / Real.log (Real.log (Real.log T)) +
      2 * (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T)) +
    30 * ((Real.log (Real.log (Real.log T)) + Real.log 3) / Real.log (Real.log T)) +
    30 * C_R / (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log T))
  have hterm1 : Tendsto (fun T : ℝ ↦ 4 / Real.log (Real.log (Real.log T))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_log_log_atTop
  have hterm2 : Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T))
      atTop (𝓝 0) :=
    tendsto_log_sq_div_self_atTop.comp tendsto_log_log_atTop
  have h12 : Tendsto (fun T : ℝ ↦
      C_P * (4 / Real.log (Real.log (Real.log T)) +
        2 * (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T))) atTop (𝓝 0) := by
    simpa [mul_div_assoc'] using (hterm1.add (hterm2.const_mul 2)).const_mul C_P
  have hterm3 : Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T)) + Real.log 3) / Real.log (Real.log T))
      atTop (𝓝 0) :=
    (tendsto_log_add_div_self_atTop (Real.log 3) (by positivity)).comp tendsto_log_log_atTop
  have h3 : Tendsto (fun T : ℝ ↦
      30 * ((Real.log (Real.log (Real.log T)) + Real.log 3) / Real.log (Real.log T)))
      atTop (𝓝 0) := by
    simpa using hterm3.const_mul 30
  have hterm4 : Tendsto
      (fun T : ℝ ↦ 30 * C_R / (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log T)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (Real.exp_pos _) tendsto_log_log_atTop)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (h12.add h3).add hterm4
  refine ⟨δ, hδ_tendsto, ?_⟩
  have hL2_big : ∀ᶠ T in atTop,
      max (max 256 C_R) ((8 * B₀ + 4) ^ 4) ≤ Real.log (Real.log T) :=
    tendsto_log_log_atTop.eventually (eventually_ge_atTop _)
  have hL3_big : ∀ᶠ T in atTop, 4 ≤ Real.log (Real.log (Real.log T)) :=
    tendsto_log_log_log_atTop.eventually (eventually_ge_atTop 4)
  have hδ_small : ∀ᶠ T in atTop,
      C_P * (4 / Real.log (Real.log (Real.log T)) +
        2 * (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T)) ≤ 1 :=
    h12.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hx_ge_X0 : ∀ᶠ T in atTop, max (Real.exp 600) X₀ ≤ resonatorParamX T :=
    tendsto_resonatorParamX.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 10)),
      hratio, hL2_big, hL3_big, hδ_small, hx_ge_X0]
    with T hT_exp10 hratioT hL2 hL3 hCP_err hxX ℓ hℓ
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_exp10
  have hL_ge_exp10 : Real.exp 10 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT_exp10
  have hL_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 10) hL_ge_exp10
  have hL2_256 : 256 ≤ Real.log (Real.log T) :=
    (le_max_left 256 C_R).trans ((le_max_left _ _).trans hL2)
  have hCR_le : C_R ≤ Real.log (Real.log T) :=
    (le_max_right 256 C_R).trans ((le_max_left _ _).trans hL2)
  have hB0_pow : (8 * B₀ + 4) ^ 4 ≤ Real.log (Real.log T) := (le_max_right _ _).trans hL2
  have hL2_pos : 0 < Real.log (Real.log T) := by linarith
  have hx_exp600 : Real.exp 600 ≤ resonatorParamX T := (le_max_left _ _).trans hxX
  have hx_X0 : X₀ ≤ resonatorParamX T := (le_max_right _ _).trans hxX
  have hx3 : 3 ≤ resonatorParamX T :=
    (by linarith [Real.add_one_le_exp 600] : (3 : ℝ) ≤ Real.exp 600).trans hx_exp600
  have hb1 : 1 ≤ resonatorParamB T := by
    rw [resonatorParamB_def]
    exact Nat.floor_pos.mpr (by linarith)
  have hb2 : 2 ≤ resonatorParamB T := by
    rw [resonatorParamB_def]
    exact_mod_cast (Nat.le_floor (by norm_num; linarith) : 2 ≤ ⌊Real.log (Real.log T)⌋₊)
  have hb_ge_half : Real.log (Real.log T) / 2 ≤ (resonatorParamB T : ℝ) := by
    rw [resonatorParamB_def]
    have hlt := Nat.lt_floor_add_one (Real.log (Real.log T))
    linarith
  have hL2_quarter_ge4 : 4 ≤ (Real.log (Real.log T)) ^ (1 / 4 : ℝ) := by
    have h4 : (4 : ℝ) ^ (4 : ℕ) ≤ ((Real.log (Real.log T)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((Real.log (Real.log T)) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hL2_pos.le]
      norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hL2_pos.le _) h4
  have hL3_le : Real.log (Real.log (Real.log T)) ≤ 4 * (Real.log (Real.log T)) ^ (1 / 4 : ℝ) :=
    log_le_four_mul_rpow_quarter hL2_pos
  have hlog3_le3 : Real.log 3 ≤ 3 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hL3_log3_le_quarter :
      Real.log (Real.log (Real.log T)) + Real.log 3 ≤ Real.log (Real.log T) / 4 := by
    have h1 : Real.log (Real.log (Real.log T)) + Real.log 3 ≤
        5 * (Real.log (Real.log T)) ^ (1 / 4 : ℝ) := by linarith
    have h34_ge : 20 ≤ (Real.log (Real.log T)) ^ (3 / 4 : ℝ) := by
      have hpow3 : (4 : ℝ) ^ 3 ≤ ((Real.log (Real.log T)) ^ (1 / 4 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hL2_quarter_ge4 3
      have hpow_eq : ((Real.log (Real.log T)) ^ (1 / 4 : ℝ)) ^ 3 =
          (Real.log (Real.log T)) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le]
        norm_num
      linarith
    have hsplit : Real.log (Real.log T) =
        (Real.log (Real.log T)) ^ (3 / 4 : ℝ) * (Real.log (Real.log T)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hL2_pos]
      norm_num
    nlinarith [Real.rpow_nonneg hL2_pos.le (1 / 4 : ℝ)]
  have hlogx_eq : Real.log (resonatorParamX T) =
      Real.log (Real.log T) - (Real.log (Real.log (Real.log T)) + Real.log 3) := by
    rw [resonatorParamX_def, Real.log_div hL_pos.ne' (by positivity),
      Real.log_mul (by norm_num) hL2_pos.ne']
    ring
  have hlogx_ge_34 : (3 / 4 : ℝ) * Real.log (Real.log T) ≤ Real.log (resonatorParamX T) := by
    linarith
  have hlogx_ge_half : Real.log (Real.log T) / 2 ≤ Real.log (resonatorParamX T) := by linarith
  have hlogx_le_L2 : Real.log (resonatorParamX T) ≤ Real.log (Real.log T) := by
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hδ_nn : 0 ≤ δ T := by
    dsimp only [δ]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hrat := hratioT ℓ hℓ
  by_cases hℓ_small : ℓ ≤ 29
  · exact zetaDerivMax_ge_asymp_small hC_P_pos hC_R_pos rfl hL2_256 hL3 hb_ge_half hlogx_eq
      hlogx_ge_half hlogx_le_L2 hCP_err
      (fun J hJ1 ↦ hprop (resonatorParamX T) (resonatorParamB T) J ℓ hx3 hb1 hJ1)
      hrat hℓ_small
  · push Not at hℓ_small
    exact zetaDerivMax_ge_asymp_large hB₀_pos hCR_le hB0_pow hx_exp600 hb_ge_half
      hlogx_ge_34 hlogx_le_L2 hL2_256 hδ_nn
      (fun hB hr4 ↦ hpowerset (resonatorParamX T) (resonatorParamB T) 4 ℓ hx_X0 hB hb2
        (by norm_num) hr4)
      hrat hℓ_small

/-- Uniform $\varepsilon$-form of the asymptotic lower bound on $Z^{(\ell)}(T)$: for every
$\varepsilon > 0$, for all sufficiently large $T$ and all $\ell \in \mathbb{N}$ with
$\ell \le (\log T) / (\log_2 T)$,
$(1 - \varepsilon) \frac{e^\gamma}{\ell + 1} (\log_2 T)^{\ell + 1} \le Z^{(\ell)}(T)$. -/
theorem forall_eps_eventually_zetaDerivMax_ge :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ ℓ : ℕ,
      (ℓ : ℝ) ≤ Real.log T / Real.log (Real.log T) →
      (1 - ε) * (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
          (Real.log (Real.log T)) ^ (ℓ + 1) ≤
        zetaDerivMax ℓ T := by
  intro ε hε
  obtain ⟨δ, hδ_tendsto, hmain⟩ := zetaDerivMax_ge_asymp
  have hδ_lt : ∀ᶠ T in atTop, δ T < ε := hδ_tendsto.eventually (Iio_mem_nhds hε)
  have hL2_ge1 : ∀ᶠ T in atTop, 1 ≤ Real.log (Real.log T) :=
    tendsto_log_log_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hmain, hδ_lt, hL2_ge1] with T hT hδ hL2 ℓ hℓ
  have hL2_nn : 0 ≤ Real.log (Real.log T) := by linarith
  have hfactor_nn : 0 ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
      (Real.log (Real.log T)) ^ (ℓ + 1) := by positivity
  calc (1 - ε) * (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
        (Real.log (Real.log T)) ^ (ℓ + 1)
      = ((Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
          (Real.log (Real.log T)) ^ (ℓ + 1)) * (1 - ε) := by ring
    _ ≤ ((Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
          (Real.log (Real.log T)) ^ (ℓ + 1)) * (1 - δ T) :=
        mul_le_mul_of_nonneg_left (by linarith) hfactor_nn
    _ ≤ zetaDerivMax ℓ T := hT ℓ hℓ

/-- Specialization of the asymptotic lower bound on $Z^{(\ell)}(T)$ to $\ell = 0$, recovering
Littlewood's $(1 - \varepsilon) e^\gamma \log_2 T$ lower bound on $[T, 2T]$ for every
$\varepsilon > 0$ and all sufficiently large $T$. -/
theorem zetaDerivMax_zero_ge_asymp :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      (1 - ε) * Real.exp Real.eulerMascheroniConstant * Real.log (Real.log T) ≤
        zetaDerivMax 0 T := by
  intro ε hε
  have hT_exp : ∀ᶠ T in atTop, Real.exp (Real.exp 1) ≤ T :=
    eventually_ge_atTop (Real.exp (Real.exp 1))
  filter_upwards [forall_eps_eventually_zetaDerivMax_ge ε hε, hT_exp] with T hmain hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL_ge : Real.exp 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hL_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 1) hL_ge
  have hL2_ge : 1 ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hL_pos).mpr hL_ge
  have h0_le : ((0 : ℕ) : ℝ) ≤ Real.log T / Real.log (Real.log T) := by
    rw [Nat.cast_zero]
    positivity
  have h := hmain 0 h0_le
  simpa using h

end MainTheorem

end Papers.arxiv_2203_16086
