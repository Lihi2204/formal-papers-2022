module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.LowDepthResidue
public import Papers.arxiv_2211_07691.HardWordPoly
public import Papers.arxiv_2211_07691.HardNSM
public import Papers.arxiv_2211_07691.Homogenization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic

/-!
# Main Low-Depth Homogeneous Formula and General Circuit Lower Bounds

Formalization of Intro Theorem 1 (`sec_intro.tex:43-53`), Section 4.5
(`sec_low_depth_lb.tex:266-344`: Theorems 4.10–4.11 and Corollaries 4.12–4.13), and Appendix C.5
(`app_low_depth_lb.tex:239-284`, the `2^{-Ω(k)} n^{O(γ)}` barrier):

- `intro_theorem_shifted_partials_low_depth`: Intro Theorem 1 (`SP_{k, ℓ}(C)` upper bound against
  `min(M(n, k) * M(n, ℓ), M(n, d - k + ℓ))` and matching explicit hard polynomial lower bound).
- `low_depth_homog_formula_imm_lb` and `low_depth_homog_formula_imm_lb_log_deg`: Theorem 4.10
  (`thm:final-lb`) for homogeneous product-depth `≤ Δ` formulas computing `IMM_{n, d}`.
- `low_depth_homog_formula_nw_lb_depth_one` and `low_depth_homog_formula_nw_lb`: Theorem 4.11
  (`thm:final-lb-nw`) for homogeneous product-depth `≤ Δ` formulas computing `NW_{q, d, k}`,
  together with Formalization Note #2 (`nw_depth_one_counterexample_small_q`: when `q < d`,
  `NW_{q, d, k}` has a product-depth `1` homogeneous formula of size `≤ (d + 1) * q ^ q + 1`).
- `low_depth_circuit_imm_lb`: Corollary 4.12 (`cor:gen-lb`) for simple general `SPCircuit`s
  computing `IMM_{n, d}` over characteristic `0` or `> d`.
- `low_depth_circuit_nw_lb` and `low_depth_circuit_stitchedNW_lb`: Corollary 4.13 for simple
  general `SPCircuit`s computing `NW` and stitched `NW` (with `2 * Δ`-parameterized `k`), together
  with Formalization Note #3 (`nw_cor413_delta_mismatch_witness`).
- `shifted_partials_barrier`: Appendix C.5 (`app:2d-discuss`) proving
  `min(M(n, k) M(n, ℓ), M(n, ℓ + d - k)) / (M(n, k₀) M(n, ℓ + ℓ₀)) ≤ 2^{-Ω(k)} n^{O(γ)}`.
- Unconditional non-degenerate joint-hypothesis witnesses for `IMM` and `NW`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Helper lemmas for parameters, Intro Theorem 1, and `homogFactor` -/

section Helpers

/-- For `Δ ≥ 2` and `20 ≤ lowDepthTau d Δ`, `lowDepthK d Δ ≤ d / 2 - √d / 8`. -/
theorem lowDepthK_le_half_sub_sqrt_div_eight {d Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hτ : 20 ≤ lowDepthTau d Δ) :
    (lowDepthK d Δ : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8 := by
  set τ := lowDepthTau d Δ
  set α := lowDepthAlpha τ Δ
  have hτ_le_pow : (τ : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) := lowDepthTau_le d Δ
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hd0 : d = 0 := by
      have : d < 1 := by exact_mod_cast hlt
      omega
    have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (Δ : ℤ)) := by positivity
    rw [hd0, Nat.cast_zero, Real.zero_rpow hexp_pos.ne'] at hτ_le_pow
    have hτ20 : (20 : ℝ) ≤ τ := by exact_mod_cast hτ
    linarith
  have hτ_le_sqrt : (τ : ℝ) ≤ Real.sqrt d := by
    have hexp : (2 : ℝ) ^ (1 - (Δ : ℤ)) ≤ (1 / 2 : ℝ) := by
      have h1 : 1 - (Δ : ℤ) ≤ (-1 : ℤ) := by omega
      calc (2 : ℝ) ^ (1 - (Δ : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) h1
        _ = 1 / 2 := by norm_num
    rw [Real.sqrt_eq_rpow]
    exact hτ_le_pow.trans (Real.rpow_le_rpow_of_exponent_le hd_ge1 hexp)
  have hα_ub := lowDepthAlpha_le_one_sub_half_inv (by omega : 2 ≤ τ) hΔ
  have hα_bds := lowDepthAlpha_bounds (by omega : 1 ≤ τ) (by omega : 1 ≤ Δ)
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast (show 0 < τ by omega)
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have hα_sqrt : α ≤ 1 - 1 / (2 * Real.sqrt d) := by
    have : 1 / (2 * Real.sqrt d) ≤ 1 / (2 * (τ : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hratio : α / (1 + α) ≤ 1 / 2 - 1 / (8 * Real.sqrt d) := by
    have h1α_pos : 0 < 1 + α := by
      have hτ20 : (20 : ℝ) ≤ τ := by exact_mod_cast hτ
      have : 1 / (τ : ℝ) ≤ 1 / 20 := by rw [div_le_div_iff₀ hτ_pos (by norm_num)]; linarith
      linarith [hα_bds.1]
    have h1α_le2 : 1 + α ≤ 2 := by linarith [hα_bds.2]
    have hrew : α / (1 + α) = 1 / 2 - (1 - α) / (2 * (1 + α)) := by
      field_simp [h1α_pos.ne']; ring
    rw [hrew]
    have hlb : 1 / (8 * Real.sqrt d) ≤ (1 - α) / (2 * (1 + α)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 / (2 * Real.sqrt d) ≤ 1 - α := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * Real.sqrt d by positivity)
      have hsimpl : 8 * Real.sqrt d * (1 / (2 * Real.sqrt d)) = 4 := by
        field_simp [hsq_pos.ne']; ring
      nlinarith
    linarith
  have hk_le : (lowDepthK d Δ : ℝ) ≤ α * (d : ℝ) / (1 + α) :=
    lowDepthK_le (by omega)
  have hsq2 : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hmul : α * (d : ℝ) / (1 + α) ≤ (d : ℝ) / 2 - Real.sqrt d / 8 := by
    rw [mul_div_right_comm]
    calc α / (1 + α) * (d : ℝ)
        ≤ (1 / 2 - 1 / (8 * Real.sqrt d)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg d)
      _ = (d : ℝ) / 2 - Real.sqrt d / 8 := by
          field_simp [hsq_pos.ne']
          nlinarith
  linarith

/-- Comparison `M(n, k) * M(n, ℓ) ≤ 12 ^ d * M(n, d - k + ℓ)` when `ℓ = ⌊n d / n₀⌋` and
`n₀ = 2 (d - k) (n / k)^{k / (d - k)}` with `1 ≤ k < d ≤ n₀ ≤ n`. -/
theorem monomialCount_mul_le_shift_add {n d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (h2k : 2 * k ≤ d)
    (hdn₀ : (d : ℝ) ≤
      2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)))
    (hn₀n : 2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) ≤
      (n : ℝ)) :
    let n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
    let ℓ : ℕ := ⌊(n : ℝ) * (d : ℝ) / n₀⌋.toNat
    (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) ≤
      (12 : ℝ) ^ d * (monomialCount n (d - k + ℓ) : ℝ) := by
  dsimp only
  set n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
  set ℓ : ℕ := ⌊(n : ℝ) * (d : ℝ) / n₀⌋.toNat
  have hd_pos : 0 < d := by omega
  have hdn : d ≤ n := by exact_mod_cast (hdn₀.trans hn₀n)
  have hn_pos : 0 < n := by omega
  have hn₀_pos : (0 : ℝ) < n₀ := lt_of_lt_of_le (by exact_mod_cast hd_pos) hdn₀
  have hℓ_cast : (ℓ : ℝ) = (⌊(n : ℝ) * (d : ℝ) / n₀⌋ : ℝ) := by
    dsimp only [ℓ]
    exact_mod_cast Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) / n₀))
  have hℓ_ge_d : d ≤ ℓ := by
    have h1 : (d : ℝ) ≤ (n : ℝ) * (d : ℝ) / n₀ := by
      rw [le_div_iff₀ hn₀_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have h2 : (d : ℝ) ≤ (ℓ : ℝ) := by
      rw [hℓ_cast]; exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast h1))
    exact_mod_cast h2
  have hℓ_le_n : ℓ ≤ n := by
    have h1 : (n : ℝ) * (d : ℝ) / n₀ ≤ (n : ℝ) := by
      rw [div_le_iff₀ hn₀_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (ℓ : ℝ) ≤ (n : ℝ) := by rw [hℓ_cast]; exact (Int.floor_le _).trans h1
    exact_mod_cast h2
  have hrat := (monomialCount_ratio_bounds (show 1 ≤ d - k by omega) (by omega : d - k ≤
    ℓ) hℓ_le_n).1
  have hmℓ_pos : (0 : ℝ) < monomialCount n ℓ := by exact_mod_cast monomialCount_pos hn_pos ℓ
  rw [Nat.add_comm ℓ (d - k)] at hrat
  have hM_lb : ((n : ℝ) / (2 * (ℓ : ℝ))) ^ (d - k) * (monomialCount n ℓ : ℝ) ≤
      (monomialCount n (d - k + ℓ) : ℝ) := by
    rwa [le_div_iff₀ hmℓ_pos] at hrat
  have hℓ_ub : (ℓ : ℝ) ≤ (n : ℝ) * (d : ℝ) / n₀ := by rw [hℓ_cast]; exact Int.floor_le _
  have hbase_ge : ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) / 2 ≤
      (n : ℝ) / (2 * (ℓ : ℝ)) := by
    have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
    have h1 : n₀ / (2 * (d : ℝ)) ≤ (n : ℝ) / (2 * (ℓ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := (le_div_iff₀ hn₀_pos).mp hℓ_ub
      nlinarith
    have h2 : ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) / 2 ≤ n₀ / (2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hd_le_2dk : (d : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) := by
        exact_mod_cast (show d ≤ 2 * (d - k) by omega)
      dsimp only [n₀]
      have hpos : 0 ≤ ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) := by positivity
      nlinarith
    exact h2.trans h1
  have hpow_ge : ((2 : ℝ) ^ (d - k))⁻¹ * ((n : ℝ) / (k : ℝ)) ^ k ≤
      ((n : ℝ) / (2 * (ℓ : ℝ))) ^ (d - k) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_ge (d - k)
    rw [div_pow, ← Real.rpow_natCast (((n : ℝ) / (k : ℝ)) ^ _),
      ← Real.rpow_mul (by positivity)] at h1
    have hdk_ne : ((d - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d - k ≠ 0 by omega)
    rw [div_mul_cancel₀ _ hdk_ne, Real.rpow_natCast, div_eq_inv_mul] at h1
    exact h1
  have hMk_ub := (monomialCount_bounds hn_pos hk (by omega : k ≤ n)).2
  have h12 : (6 : ℝ) ^ k * (2 : ℝ) ^ (d - k) ≤ (12 : ℝ) ^ d := by
    calc (6 : ℝ) ^ k * (2 : ℝ) ^ (d - k)
        ≤ (6 : ℝ) ^ d * (2 : ℝ) ^ d :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hkd.le)
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d k)) (by positivity) (by positivity)
      _ = (12 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  calc (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)
      ≤ (6 * (n : ℝ) / (k : ℝ)) ^ k * (monomialCount n ℓ : ℝ) := by gcongr
    _ = ((6 : ℝ) ^ k * (2 : ℝ) ^ (d - k)) *
          ((((2 : ℝ) ^ (d - k))⁻¹ * ((n : ℝ) / (k : ℝ)) ^ k) * (monomialCount n ℓ : ℝ)) := by
        rw [mul_div_assoc, mul_pow]
        have h2ne : (2 : ℝ) ^ (d - k) ≠ 0 := by positivity
        field_simp [h2ne]
    _ ≤ (12 : ℝ) ^ d * (((n : ℝ) / (2 * (ℓ : ℝ))) ^ (d - k) * (monomialCount n ℓ : ℝ)) := by
        gcongr
    _ ≤ (12 : ℝ) ^ d * (monomialCount n (d - k + ℓ) : ℝ) := by gcongr

/-- Elementary bound `homogFactor d ≤ 4096 ^ d` for all `d ≥ 1`. -/
theorem homogFactor_le_pow {d : ℕ} (hd : 1 ≤ d) : homogFactor d ≤ 4096 ^ d := by
  rw [homogFactor_eq]
  have h2d : d + 2 ≤ 4 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
      omega
  have h16 : 16 ≤ 8 ^ d * 2 ^ d := by
    calc 16 = 8 ^ 1 * 2 ^ 1 := by norm_num
      _ ≤ 8 ^ d * 2 ^ d :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd) (Nat.pow_le_pow_right (by omega) hd)
  calc 16 * (d + 2) ^ 3 * 4 ^ d
      ≤ (8 ^ d * 2 ^ d) * (4 ^ d) ^ 3 * 4 ^ d := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h16 (Nat.pow_le_pow_left h2d 3))
    _ = (8 * 2 * 4 ^ 3 * 4) ^ d := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm d 3, pow_mul]
    _ = 4096 ^ d := by norm_num

end Helpers

/-! ### Intro Theorem 1: Shifted partials upper bound and matching hard polynomial -/

section IntroTheorem1

/-- **Intro Theorem 1 (Upper bound)** (`sec_intro.tex:43-47`): for any homogeneous formula `C` of
product-depth `≤ Δ` computing a homogeneous degree-`d` polynomial in `n` variables, with
`1 ≤ Δ`, `20 ≤ lowDepthTau d Δ`, `k := lowDepthK d Δ`, `n₀ := 2 (d - k) (n / k)^{k / (d - k)}`,
`d ≤ n₀ ≤ n`, and `ℓ := ⌊n d / n₀⌋`, we have
`SP_{k, ℓ}(C) ≤
  C.nodeCount * 41472^d / (n / d)^{d^{2^{1 - Δ}} / 120} * min(M(n, k) M(n, ℓ), M(n, d - k + ℓ))`. -/
theorem intro_theorem_shifted_partials_ub {n d Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hτ : 20 ≤ lowDepthTau d Δ)
    (hdn₀ : (d : ℝ) ≤
      2 * ((d - lowDepthK d Δ : ℕ) : ℝ) *
        ((n : ℝ) / (lowDepthK d Δ : ℝ)) ^ ((lowDepthK d Δ : ℝ) / ((d - lowDepthK d Δ : ℕ) : ℝ)))
    (hn₀n : 2 * ((d - lowDepthK d Δ : ℕ) : ℝ) *
      ((n : ℝ) / (lowDepthK d Δ : ℝ)) ^ ((lowDepthK d Δ : ℝ) / ((d - lowDepthK d Δ : ℕ) : ℝ)) ≤
      (n : ℝ))
    (C : SPFormula K n) (hhom : IsHomogeneousFormula C)
    (hpd : C.productDepth ≤ Δ) (hD : C.polynomial.IsHomogeneous d) :
    let k := lowDepthK d Δ
    let n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
    let ℓ : ℕ := ⌊(n : ℝ) * (d : ℝ) / n₀⌋.toNat
    (shiftedPartialDim k ℓ C.polynomial : ℝ) ≤
      (C.nodeCount : ℝ) * (41472 : ℝ) ^ d /
        ((n : ℝ) / (d : ℝ)) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120) *
        min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
          (monomialCount n (d - k + ℓ) : ℝ) := by
  dsimp only
  set k := lowDepthK d Δ
  set n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
  set ℓ : ℕ := ⌊(n : ℝ) * (d : ℝ) / n₀⌋.toNat
  set γ : ℝ := (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120
  have hk_bds := lowDepthK_bounds hΔ hτ
  have hd_ge20 : 20 ≤ d := by
    have hτ20 : (20 : ℝ) ≤ lowDepthTau d Δ := by exact_mod_cast hτ
    have hτ_le := lowDepthTau_le d Δ
    by_contra hlt
    have hd_lt : (d : ℝ) < 20 := by exact_mod_cast (show d < 20 by omega)
    have hexp_le1 : (2 : ℝ) ^ (1 - (Δ : ℤ)) ≤ 1 := by
      have h0 : 1 - (Δ : ℤ) ≤ 0 := by omega
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h0
    have hpow : (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) ≤ max 1 (d : ℝ) := by
      rcases le_or_gt (d : ℝ) 1 with hle1 | hgt1
      · exact (Real.rpow_le_one (Nat.cast_nonneg d) hle1 (by positivity)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le hexp_le1).trans
          (by rw [Real.rpow_one]; exact le_max_right _ _)
    have : max 1 (d : ℝ) < 20 := max_lt (by norm_num) hd_lt
    linarith
  have hk1 : 1 ≤ k := by
    have : (5 : ℝ) ≤ k := by linarith [hk_bds.1, show (20 : ℝ) ≤ d by exact_mod_cast hd_ge20]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have h2k : 2 * k ≤ d := by
    have : (2 * k : ℝ) ≤ d := by linarith [hk_bds.2]
    exact_mod_cast this
  have hkd : k < d := by omega
  have hdn : d ≤ n := by exact_mod_cast (hdn₀.trans hn₀n)
  have hn_pos : 0 < n := by omega
  have hγ_nn : 0 ≤ γ := by positivity
  obtain ⟨s, ts, ds, Q, hs_le, hpoly, hspec⟩ :=
    low_depth_formula_high_residue hΔ hτ C hhom hpd hD
  -- First prove `SP_{k, ℓ}(C) ≤ s * 3456^d / (n / d)^γ * M(n, k) * M(n, ℓ)` via
  -- `high_residue_sp_size_lb`!
  have hsp_ub : (shiftedPartialDim k ℓ C.polynomial : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ ≤
      (s : ℝ) * ((3456 : ℝ) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) := by
    by_cases hsp0 : shiftedPartialDim k ℓ C.polynomial = 0
    · rw [hsp0, Nat.cast_zero, zero_mul]; positivity
    · have hsp_pos : (0 : ℝ) < shiftedPartialDim k ℓ C.polynomial := by
        exact_mod_cast Nat.pos_of_ne_zero hsp0
      have hmk_pos : (0 : ℝ) < monomialCount n k := by exact_mod_cast monomialCount_pos hn_pos k
      have hmℓ_pos : (0 : ℝ) < monomialCount n ℓ := by exact_mod_cast monomialCount_pos hn_pos ℓ
      set c_sp : ℝ :=
        (shiftedPartialDim k ℓ C.polynomial : ℝ) /
          ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
      have hc_pos : 0 < c_sp := by positivity
      have hSP_eq : c_sp * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) ≤
          (shiftedPartialDim k ℓ C.polynomial : ℝ) := by
        dsimp only [c_sp]
        rw [mul_assoc, div_mul_cancel₀ _ (mul_pos hmk_pos hmℓ_pos).ne']
      have hlb := high_residue_sp_size_lb hk1 hkd hdn₀ hn₀n (by norm_num : (1 : ℝ) ≤ 2) hc_pos hγ_nn
        le_rfl (fun i j => (hspec i).1 j) (fun i j => (hspec i).2.1 j)
        (fun i => (hspec i).2.2.1) (fun i => (hspec i).2.2.2) hpoly hSP_eq
      have h3456 : (1728 * 2 : ℝ) ^ d = (3456 : ℝ) ^ d := by norm_num
      rw [h3456] at hlb
      have hmul := mul_le_mul_of_nonneg_right hlb
        (show (0 : ℝ) ≤ (3456 : ℝ) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) by
          positivity)
      have hrew : c_sp * ((3456 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (d : ℝ)) ^ γ *
          ((3456 : ℝ) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) =
          (shiftedPartialDim k ℓ C.polynomial : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ := by
        dsimp only [c_sp]
        have h1 : (3456 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [h1, hmk_pos.ne', hmℓ_pos.ne']
      rwa [hrew] at hmul
  -- Combine with `M(n, k) M(n, ℓ) ≤ 12^d * min(M(n, k) M(n, ℓ), M(n, d - k + ℓ))`!
  have hmin_ge : (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) ≤
      (12 : ℝ) ^ d * min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
        (monomialCount n (d - k + ℓ) : ℝ) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ (monomialCount_mul_le_shift_add hk1 hkd h2k hdn₀ hn₀n)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hnd_pos : (0 : ℝ) < ((n : ℝ) / (d : ℝ)) ^ γ := by
    have : (0 : ℝ) < (n : ℝ) / (d : ℝ) := by positivity
    exact Real.rpow_pos_of_pos this γ
  have hsR : (s : ℝ) ≤ (C.nodeCount : ℝ) := by exact_mod_cast hs_le
  have h41472 : (3456 : ℝ) ^ d * (12 : ℝ) ^ d = (41472 : ℝ) ^ d := by
    rw [← mul_pow]; norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hnd_pos]
  calc (shiftedPartialDim k ℓ C.polynomial : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ
      ≤ (s : ℝ) * ((3456 : ℝ) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) := hsp_ub
    _ ≤ (C.nodeCount : ℝ) *
          ((3456 : ℝ) ^ d * ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))) := by
        rw [mul_assoc ((3456 : ℝ) ^ d)]; gcongr
    _ ≤ (C.nodeCount : ℝ) * ((3456 : ℝ) ^ d * ((12 : ℝ) ^ d *
          min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
            (monomialCount n (d - k + ℓ) : ℝ))) := by gcongr
    _ = (C.nodeCount : ℝ) * (41472 : ℝ) ^ d *
          min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
            (monomialCount n (d - k + ℓ) : ℝ) := by
        rw [← h41472]; ring

/-- **Intro Theorem 1 (Matching hard polynomial)** (`sec_intro.tex:48-51`): for the explicit `NW`
polynomial `rename e (nwPoly K q d k)`, its shifted partials measure achieves
`SP_{k, ℓ}(NW) ≥ 360^(-d) * min(M(N, k) * M(N, ℓ), M(N, d - k + ℓ))`. -/
theorem intro_theorem_shifted_partials_hard_nw {n q d k : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hq_prime : q.Prime) (hq_lo : n / (2 * d) ≤ q) (hq_hi : q ≤ n / d)
    (hk_lo : d ≤ 30 * k) (hk_hi : (k : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8)
    (e : Fin d × Fin q ≃ Fin (q * d)) :
    let n₀ : ℝ :=
      2 * ((d - k : ℕ) : ℝ) * (((q * d : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
    let ℓ : ℕ := ⌊((q * d : ℕ) : ℝ) * (d : ℝ) / n₀⌋.toNat
    ((360 : ℝ) ^ d)⁻¹ *
        min ((monomialCount (q * d) k : ℝ) * (monomialCount (q * d) ℓ : ℝ))
          (monomialCount (q * d) (d - k + ℓ) : ℝ) ≤
      (shiftedPartialDim k ℓ
        (rename e (@nwPoly K _ q d k ⟨hq_prime.ne_zero⟩)) : ℝ) := by
  dsimp only
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact nwPoly_hard_sp hd_lo hd_hi hq_prime hq_lo hq_hi hk_lo hk_hi e

end IntroTheorem1

/-! ### Theorem 4.10: Low-depth homogeneous formula lower bound for `IMM` -/

section Theorem410

/-- **Theorem 4.10 (Low-depth homogeneous formula lower bound for `IMM`)** (`thm:final-lb`,
`sec_low_depth_lb.tex:268-291`): for any `Δ ≥ 1`, `20 ≤ lowDepthTau d Δ`, `2 ^ 101 ≤ n`, and any
homogeneous formula `C` of product-depth `≤ Δ` computing `IMM_{n, d}` over any field `K`,
`((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * d)) ^ (d^{2^{1 - Δ}} / 120) ≤ C.nodeCount`. -/
theorem low_depth_homog_formula_imm_lb {n d Δ N : ℕ} [NeZero n] (hΔ : 1 ≤ Δ)
    (hτ : 20 ≤ lowDepthTau d Δ) (hn : 2 ^ 101 ≤ n)
    (e : Fin N → Fin d × Fin n × Fin n)
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n d)
    (hhom : IsHomogeneousFormula C) (hpd : C.productDepth ≤ Δ) :
    ((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * (d : ℝ))) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 -
      (Δ : ℤ))) / 120) ≤
      (C.nodeCount : ℝ) := by
  classical
  set h := Nat.log 2 n
  have hh_ge : 101 ≤ h := Nat.le_log_of_pow_le (by norm_num) hn
  have h2h_le : 2 ^ h ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2h_half : (n : ℝ) / 2 ≤ ((2 ^ h : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * 2 ^ h := by rw [pow_succ'] at hn_lt; omega
    have hR : (n : ℝ) ≤ 2 * ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  set k := lowDepthK d Δ
  have hk_bds := lowDepthK_bounds hΔ hτ
  have hd_ge20 : 20 ≤ d := by
    have hτ20 : (20 : ℝ) ≤ lowDepthTau d Δ := by exact_mod_cast hτ
    have hτ_le := lowDepthTau_le d Δ
    by_contra hlt
    have hd_lt : (d : ℝ) < 20 := by exact_mod_cast (show d < 20 by omega)
    have hexp_le1 : (2 : ℝ) ^ (1 - (Δ : ℤ)) ≤ 1 := by
      have h0 : 1 - (Δ : ℤ) ≤ 0 := by omega
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h0
    have hpow : (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) ≤ max 1 (d : ℝ) := by
      rcases le_or_gt (d : ℝ) 1 with hle1 | hgt1
      · exact (Real.rpow_le_one (Nat.cast_nonneg d) hle1 (by positivity)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le hexp_le1).trans
          (by rw [Real.rpow_one]; exact le_max_right _ _)
    have : max 1 (d : ℝ) < 20 := max_lt (by norm_num) hd_lt
    linarith
  have hk1 : 1 ≤ k := by
    have : (5 : ℝ) ≤ k := by linarith [hk_bds.1, show (20 : ℝ) ≤ d by exact_mod_cast hd_ge20]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have hd30 : d ≤ 30 * k := by
    have : (d : ℝ) ≤ 4 * (k : ℝ) := by linarith [hk_bds.1]
    have h4 : d ≤ 4 * k := by exact_mod_cast this
    omega
  have h2k : 2 * k ≤ d := by
    have : (2 * k : ℝ) ≤ d := by linarith [hk_bds.2]
    exact_mod_cast this
  obtain ⟨w, n₀, hw_unb, hw_bal, hNw_lo, _, hn₀_2d, h3n₀_le, hn₀_form, hhard⟩ :=
    wordPoly_hard_sp_app (K := K) (by omega : 100 < h) hk1 hd30 h2k
  set Nw := Fintype.card (WordVar w)
  let f : WordVar w ≃ Fin Nw := Fintype.equivFin (WordVar w)
  obtain ⟨C', hC'_poly, hC'_pd, hC'_nc, hC'_hom_fn, _⟩ :=
    exists_formula_wordPolyAllSinks_of_imm_balanced hw_unb hw_bal h2h_le e f C hC
  have hC'_hom : IsHomogeneousFormula C' := hC'_hom_fn hhom
  have hC'_deg : C'.polynomial.IsHomogeneous d := by
    rw [hC'_poly]
    have hsm : (wordPolyAllSinks K w).IsHomogeneous d := by
      rw [← sum_wordPoly]
      refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
      unfold wordPoly
      refine IsHomogeneous.sum _ _ _ fun x _ => ?_
      split_ifs
      · simpa using IsHomogeneous.prod Finset.univ
          (fun i : Fin d => (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K))
          (fun _ => 1) fun _ _ => isHomogeneous_X K _
      · exact isHomogeneous_zero _ _ _
    exact IsHomogeneous.rename_isHomogeneous hsm
  obtain ⟨s, ts, ds, Q, hs_le, hdecomp, hspec⟩ :=
    low_depth_formula_high_residue hΔ hτ C' hC'_hom (hC'_pd.trans hpd) hC'_deg
  have hSP := (hhard f).2
  have hlb := high_residue_sp_size_lb hk1 (by omega : k < d)
    (by exact_mod_cast (show d ≤ n₀ by omega))
    (by exact_mod_cast (show n₀ ≤ Nw by omega))
    (by norm_num : (1 : ℝ) ≤ 2) (by positivity : (0 : ℝ) < ((4860 : ℝ) ^ d)⁻¹)
    (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120)
    hn₀_form (fun i j => (hspec i).1 j) (fun i j => (hspec i).2.1 j)
    (fun i => (hspec i).2.2.1) (fun i => (hspec i).2.2.2) (hC'_poly.symm.trans hdecomp) hSP
  have hNw_ge_half : (n : ℝ) / 2 ≤ (Nw : ℝ) := by
    have h1 : 2 ^ h ≤ Nw := (Nat.le_mul_of_pos_left (2 ^ h) (by omega : 0 < k)).trans hNw_lo
    exact h2h_half.trans (by exact_mod_cast h1)
  have hratio_ge : (n : ℝ) / (2 * (d : ℝ)) ≤ (Nw : ℝ) / (d : ℝ) := by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hNw_ge_half (Nat.cast_nonneg d)
  have hconst : ((4860 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ = ((16796160 : ℝ) ^ d)⁻¹ := by
    rw [← mul_inv, ← mul_pow]; norm_num
  have hs_C : (s : ℝ) ≤ (C.nodeCount : ℝ) := by exact_mod_cast (hs_le.trans hC'_nc)
  calc ((16796160 : ℝ) ^ d)⁻¹ *
          ((n : ℝ) / (2 * (d : ℝ))) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120)
      ≤ ((4860 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ *
          ((Nw : ℝ) / (d : ℝ)) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120) := by
        rw [hconst]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hratio_ge (by positivity)) (by positivity)
    _ ≤ (s : ℝ) := hlb
    _ ≤ (C.nodeCount : ℝ) := hs_C

/-- **Theorem 4.10 (`d = O(log n)` specialization)** (`sec_low_depth_lb.tex:273`): when
`25 * d ≤ (d^{2^{1 - Δ}} / 240) * log₂ n` (in particular whenever `d = O(log n)` and `d^{2^{1 - Δ}}`
is sufficiently large) and `4 * d^2 ≤ n`, the `2^{-O(d)}` loss is absorbed, giving
`(n : ℝ) ^ (d^{2^{1 - Δ}} / 480) ≤ C.nodeCount`. -/
theorem low_depth_homog_formula_imm_lb_log_deg {n d Δ N : ℕ} [NeZero n] (hΔ : 1 ≤ Δ)
    (hτ : 20 ≤ lowDepthTau d Δ) (hn : 2 ^ 101 ≤ n) (hd_sq : 4 * d ^ 2 ≤ n)
    (hd_log : 25 * (d : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 480 * Real.logb 2 n)
    (e : Fin N → Fin d × Fin n × Fin n)
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n d)
    (hhom : IsHomogeneousFormula C) (hpd : C.productDepth ≤ Δ) :
    (n : ℝ) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 480) ≤ (C.nodeCount : ℝ) := by
  have hbase := low_depth_homog_formula_imm_lb hΔ hτ hn e C hC hhom hpd
  set γ : ℝ := (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hτ20 : (20 : ℝ) ≤ lowDepthTau d Δ := by exact_mod_cast hτ
    have hτ_le := lowDepthTau_le d Δ
    have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (Δ : ℤ)) := by positivity
    rw [hd0, Nat.cast_zero, Real.zero_rpow hexp_pos.ne'] at hτ_le
    rw [hd0] at hτ20
    linarith
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / (2 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (2 * (d : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have : (4 * d ^ 2 : ℝ) ≤ n := by exact_mod_cast hd_sq
      linarith
    have h1 : 2 * (d : ℝ) ≤ Real.sqrt n := by
      calc 2 * (d : ℝ) = Real.sqrt ((2 * (d : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hsq
    calc Real.sqrt n * (2 * (d : ℝ)) ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hpow_half : (n : ℝ) ^ (γ / 2) ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ := by
    calc (n : ℝ) ^ (γ / 2) = (Real.sqrt n) ^ γ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by positivity)
  have h25 : ((16796160 : ℝ) ^ d) ≤ (n : ℝ) ^ (γ / 4) := by
    have h16 : (16796160 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
    have hpow2 : (16796160 : ℝ) ^ d ≤ (2 : ℝ) ^ (25 * (d : ℝ)) := by
      calc (16796160 : ℝ) ^ d ≤ ((2 : ℝ) ^ (25 : ℕ)) ^ d :=
            pow_le_pow_left₀ (by norm_num) h16 d
        _ = (2 : ℝ) ^ ((25 * d : ℕ) : ℝ) := by
            rw [← pow_mul, Real.rpow_natCast]
        _ = (2 : ℝ) ^ (25 * (d : ℝ)) := by push_cast; rfl
    have hγ4 : (n : ℝ) ^ (γ / 4) = (2 : ℝ) ^ ((γ / 4) * Real.logb 2 n) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [hγ4]
    have hγ4_eq : γ / 4 = (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 480 := by dsimp only [γ]; ring
    exact hpow2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hγ4_eq ▸ hd_log))
  have hstep : (n : ℝ) ^ (γ / 4) ≤ ((16796160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * (d : ℝ))) ^ γ := by
    rw [le_inv_mul_iff₀ (by positivity)]
    calc (16796160 : ℝ) ^ d * (n : ℝ) ^ (γ / 4)
        ≤ (n : ℝ) ^ (γ / 4) * (n : ℝ) ^ (γ / 4) := by gcongr
      _ = (n : ℝ) ^ (γ / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ := hpow_half
  have hγ4_eq : γ / 4 = (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 480 := by dsimp only [γ]; ring
  rw [← hγ4_eq]
  exact hstep.trans hbase

end Theorem410

/-! ### Theorem 4.11: Low-depth homogeneous formula lower bound for `NW` (+ Note #2) -/

section Theorem411

/-- Helper: every `k`-th partial derivative of a product of linear forms `∏_{j : Fin d} L j`
lies in the span of the `(d - k)`-fold subproducts `∏_{j ∈ Sᶜ} L j` (`S.card = k`). -/
private theorem pderivMultiset_prod_linear_mem_span {n d : ℕ}
    (L : Fin d → MvPolynomial (Fin n) K) (hL : ∀ j, (L j).IsHomogeneous 1) :
    ∀ (M : Multiset (Fin n)),
      pderivMultiset M (∏ j : Fin d, L j) ∈
        Submodule.span K ((fun S : Finset (Fin d) => ∏ j ∈ Sᶜ, L j) ''
          ((Finset.univ : Finset (Fin d)).powersetCard M.card : Set (Finset (Fin d)))) := by
  classical
  have hderiv_lin : ∀ (v : Fin n) (p : MvPolynomial (Fin n) K), p.IsHomogeneous 1 →
      ∃ c : K, pderiv v p = C c := by
    intro v p hp
    refine ⟨p.coeff (Finsupp.single v 1), ?_⟩
    ext m
    rw [coeff_pderiv, coeff_C]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [Ne.symm hm, ↓reduceIte]
      have hdeg_ne : (m + Finsupp.single v 1).degree ≠ 1 := by
        rw [map_add, Finsupp.degree_single]
        have hm_pos : 0 < m.degree := by
          by_contra h0
          apply hm; ext i
          have hle : m i ≤ m.degree := by
            change m i ≤ ∑ u ∈ m.support, m u
            by_cases hi : i ∈ m.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
          change m i = 0; omega
        omega
      have hc0 : p.coeff (m + Finsupp.single v 1) = 0 := by
        by_contra hne
        have := hp hne
        have hdeg : (m + Finsupp.single v 1).degree = 1 := by
          simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using this
        exact hdeg_ne hdeg
      rw [hc0, zero_mul]
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    rw [pderivMultiset_zero_apply]
    exact Submodule.subset_span ⟨∅, by simp, by simp⟩
  | cons v M ih =>
    rw [pderivMultiset_cons_apply, Multiset.card_cons]
    have hmap : ∀ q ∈ Submodule.span K ((fun S : Finset (Fin d) => ∏ j ∈ Sᶜ, L j) ''
        ((Finset.univ : Finset (Fin d)).powersetCard M.card : Set (Finset (Fin d)))),
        pderiv v q ∈ Submodule.span K ((fun S : Finset (Fin d) => ∏ j ∈ Sᶜ, L j) ''
          ((Finset.univ : Finset (Fin d)).powersetCard (M.card + 1) : Set (Finset (Fin d)))) := by
      intro q hq
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
        (fun a x _ hx => by
          change (pderiv v).toLinearMap (a • x) ∈ _
          rw [map_smul]
          exact Submodule.smul_mem _ a hx) hq
      rintro _ ⟨S, hS, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      rw [pderiv_finset_prod]
      refine Submodule.sum_mem _ fun j hj => ?_
      obtain ⟨c, hc⟩ := hderiv_lin v (L j) (hL j)
      rw [hc, mul_comm, ← smul_eq_C_mul]
      refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
      refine ⟨insert j S, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_powersetCard]
        have hjS : j ∉ S := Finset.mem_compl.mp hj
        exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjS, hS.2]⟩
      · exact Finset.prod_congr (by ext u; simp) fun _ _ => rfl
    exact hmap _ ih

/-- Helper: if two degree-`< k` polynomials over `ZMod q` (`q` prime) agree on a subset
`S ⊆ Fin d` with `k ≤ S.card` and `d ≤ q`, then they have identical coefficients. -/
private theorem nw_eval_eq_of_eq_on_finset {q d k : ℕ} [Fact q.Prime] (hdq : d ≤ q)
    {S : Finset (Fin d)} (hSk : k ≤ S.card) {c₁ c₂ : Fin k → ZMod q}
    (hagree : ∀ i ∈ S,
      (∑ j : Fin k, c₁ j * ((i : ℕ) : ZMod q) ^ (j : ℕ)) =
      (∑ j : Fin k, c₂ j * ((i : ℕ) : ZMod q) ^ (j : ℕ))) :
    c₁ = c₂ := by
  classical
  let P : Polynomial (ZMod q) := ∑ j : Fin k, Polynomial.monomial (j : ℕ) (c₁ j - c₂ j)
  have hP_eval : ∀ i : Fin d,
      P.eval ((i : ℕ) : ZMod q) =
        (∑ j : Fin k, c₁ j * ((i : ℕ) : ZMod q) ^ (j : ℕ)) -
        (∑ j : Fin k, c₂ j * ((i : ℕ) : ZMod q) ^ (j : ℕ)) := by
    intro i
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, sub_mul,
      Finset.sum_sub_distrib]
  have hP_zero : P = 0 := by
    by_contra hPne
    have hdeg_lt : P.natDegree < k := by
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        exact hPne (by simp [P])
      exact lt_of_le_of_lt
        (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (n := k - 1) fun j _ =>
          Nat.le_sub_one_of_lt ((Polynomial.natDegree_monomial_le _).trans_lt j.2))
        (by omega)
    let R : Finset (ZMod q) := S.image fun i : Fin d => ((i : ℕ) : ZMod q)
    have hR_card : R.card = S.card := by
      refine Finset.card_image_of_injOn fun a _ b _ hab => ?_
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le a.2 hdq),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le b.2 hdq)] at hval
      exact Fin.ext hval
    have hR_sub : R.val ⊆ P.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, hP_eval, hagree i hi, sub_self]
    have hR_le : R.card ≤ P.roots.card := by
      have hnd : R.val.Nodup := R.nodup
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hR_sub)
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  funext j
  have hc0 : P.coeff (j : ℕ) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hcoeff : P.coeff (j : ℕ) = c₁ j - c₂ j := by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : (b : ℕ) ≠ (j : ℕ) := fun h => hbj (Fin.ext h)
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact sub_eq_zero.mp (hcoeff.symm.trans hc0)

/-- Helper: applying `pderivMultiset` along a `k`-subset `S` of distinct variables `(i, val i)`
to a set-multilinear monomial `∏ i : Fin d, X (e (i, f i))` yields `∏ i ∈ Sᶜ, X (e (i, f i))`
if `f` agrees with `val` on `S`, and `0` otherwise. -/
private theorem pderivMultiset_map_finset_prod_X {n d q : ℕ} (e : Fin d × Fin q ≃ Fin n)
    (val f : Fin d → Fin q) (S : Finset (Fin d)) :
    pderivMultiset (S.val.map fun i => e (i, val i))
        (∏ i : Fin d, (X (e (i, f i)) : MvPolynomial (Fin n) K)) =
      if ∀ i ∈ S, f i = val i then ∏ i ∈ Sᶜ, (X (e (i, f i)) : MvPolynomial (Fin n) K) else 0 := by
  classical
  have hgen : ∀ (A B : Finset (Fin d)), Disjoint A B →
      pderivMultiset (A.val.map fun i => e (i, val i))
          (∏ i ∈ A ∪ B, (X (e (i, f i)) : MvPolynomial (Fin n) K)) =
        if ∀ i ∈ A, f i = val i then ∏ i ∈ B, (X (e (i, f i)) : MvPolynomial (Fin n) K)
        else 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro B _
      simp [pderivMultiset_zero]
    | @insert a A ha ih =>
      intro B hdisj
      have hdisjAB : Disjoint A B := Disjoint.mono_left (Finset.subset_insert a A) hdisj
      have haB : a ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a A)
      have ha_not : a ∉ A ∪ B := by simp [ha, haB]
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, ← Multiset.singleton_add, add_comm,
        pderivMultiset_add_apply, pderivMultiset_singleton_apply, Finset.insert_union,
        Finset.prod_insert ha_not]
      -- `e (a, val a)` does NOT occur in `∏ i ∈ A ∪ B, X (e (i, f i))`.
      have hkill_rest :
          pderiv (e (a, val a)) (∏ i ∈ A ∪ B, (X (e (i, f i)) : MvPolynomial (Fin n) K)) = 0 := by
        rw [pderiv_finset_prod]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : e (i, f i) ≠ e (a, val a) := by
          intro heq
          have hpair := e.injective heq
          have : i = a := congrArg Prod.fst hpair
          subst this
          exact ha_not hi
        rw [pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hkill_rest, mul_zero, zero_add]
      -- Now differentiate `X (e (a, f a))` with respect to `e (a, val a)`.
      by_cases hfa : f a = val a
      · rw [hfa, pderiv_X_self, mul_one, ih B hdisjAB]
        have hiff : (∀ i ∈ insert a A, f i = val i) ↔ ∀ i ∈ A, f i = val i := by
          simp [hfa]
        simp only [hiff]
      · have hne : e (a, f a) ≠ e (a, val a) := by
          intro heq
          exact hfa (congrArg Prod.snd (e.injective heq))
        rw [pderiv_X, Pi.single_eq_of_ne hne, mul_zero, map_zero]
        simp [hfa]
  have hAB := hgen S Sᶜ disjoint_compl_right
  simpa [Finset.union_compl] using hAB

/-- **Theorem 4.11 (`Δ = 1`)** (`thm:final-lb-nw`, `sec_low_depth_lb.tex:293-306`):
for prime `q`, `3 ≤ d ≤ q`, and `k = (d - 1) / 2`, any homogeneous formula `C` of product-depth
`≤ 1` computing `rename e (nwPoly K q d k)` over any field `K` has `q ^ k ≤ C.nodeCount`. -/
theorem low_depth_homog_formula_nw_lb_depth_one {q d : ℕ} (hq_prime : q.Prime)
    (hd3 : 3 ≤ d) (hdq : d ≤ q) (e : Fin d × Fin q ≃ Fin (q * d))
    (C : SPFormula K (q * d))
    (hC : C.polynomial = rename e (@nwPoly K _ q d ((d - 1) / 2) ⟨hq_prime.ne_zero⟩))
    (hhom : IsHomogeneousFormula C) (hpd : C.productDepth ≤ 1) :
    q ^ ((d - 1) / 2) ≤ C.nodeCount := by
  classical
  have : Fact q.Prime := ⟨hq_prime⟩
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  set k := (d - 1) / 2
  have hk1 : 1 ≤ k := by omega
  have hkd : k ≤ d := by omega
  have hdk_ge : k ≤ d - k := by omega
  have hC_deg : C.polynomial.IsHomogeneous d := by
    rw [hC]; exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_nwPoly K q d k)
  obtain ⟨s, ts, ds, Q, hs_le, hdecomp, hspec⟩ :=
    low_depth_formula_decomp 1 le_rfl (d : ℝ) (by exact_mod_cast (show 1 ≤ d by omega)) le_rfl
      C hhom hpd hC_deg
  -- Step 1: Upper bound `dim ⟨∂^k C⟩ ≤ s * d.choose k`.
  have hpd_ub : Module.finrank K
      (Submodule.span K (pderivSet k C.polynomial : Set (MvPolynomial (Fin (q * d)) K))) ≤
      s * d.choose k := by
    let W : Fin s → Submodule K (MvPolynomial (Fin (q * d)) K) := fun i =>
      Submodule.span K ((Finset.univ.powersetCard k).image
        (fun S : Finset (Fin (ts i)) => ∏ j ∈ Sᶜ, Q i j) : Set (MvPolynomial (Fin (q * d)) K))
    have hW_fin : ∀ i : Fin s, FiniteDimensional K (W i) := fun i =>
      FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
    have hW_dim : ∀ i : Fin s, Module.finrank K (W i) ≤ d.choose k := by
      intro i
      obtain ⟨_, hpos, hsum, hlow⟩ := hspec i
      have hts_eq : ts i = d := by
        have hts_le : ts i ≤ d := by
          calc ts i = ∑ _j : Fin (ts i), 1 := by simp
            _ ≤ ∑ j : Fin (ts i), ds i j := Finset.sum_le_sum fun j _ => hpos j
            _ = d := hsum
        have hd_le_card : d ≤ (Finset.univ.filter fun j : Fin (ts i) => ds i j = 1).card := by
          rcases hlow with h1 | ⟨δ, hδ, _⟩
          · have hpow : (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((1 : ℕ) : ℤ))) = (d : ℝ) := by norm_num
            rw [hpow] at h1
            exact_mod_cast h1
          · simp only [Finset.mem_Icc] at hδ; omega
        have hcard_le : (Finset.univ.filter fun j : Fin (ts i) => ds i j = 1).card ≤ ts i := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (ts i))) _
        omega
      have hfin := finrank_span_finset_le_card (R := K)
        ((Finset.univ.powersetCard k).image fun S : Finset (Fin (ts i)) => ∏ j ∈ Sᶜ, Q i j)
      calc Module.finrank K (W i)
          ≤ ((Finset.univ.powersetCard k).image
              fun S : Finset (Fin (ts i)) => ∏ j ∈ Sᶜ, Q i j).card := hfin
        _ ≤ (Finset.univ.powersetCard k : Finset (Finset (Fin (ts i)))).card :=
            Finset.card_image_le
        _ = (ts i).choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ = d.choose k := by rw [hts_eq]
    have hspan_le : Submodule.span K
        (pderivSet k C.polynomial : Set (MvPolynomial (Fin (q * d)) K)) ≤ ⨆ i : Fin s, W i := by
      rw [Submodule.span_le]
      rintro q hq
      rw [Finset.mem_coe, mem_pderivSet_iff] at hq
      obtain ⟨M, hMk, rfl⟩ := hq
      rw [hdecomp, map_sum]
      refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
      obtain ⟨hQi, hpos, hsum, hlow⟩ := hspec i
      have hds_one : ∀ j : Fin (ts i), ds i j = 1 := by
        have hts_le : ts i ≤ d := by
          calc ts i = ∑ _j : Fin (ts i), 1 := by simp
            _ ≤ ∑ j : Fin (ts i), ds i j := Finset.sum_le_sum fun j _ => hpos j
            _ = d := hsum
        have hd_le_card : d ≤ (Finset.univ.filter fun j : Fin (ts i) => ds i j = 1).card := by
          rcases hlow with h1 | ⟨δ, hδ, _⟩
          · have hpow : (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((1 : ℕ) : ℤ))) = (d : ℝ) := by norm_num
            rw [hpow] at h1
            exact_mod_cast h1
          · simp only [Finset.mem_Icc] at hδ; omega
        have hcard_eq :
            (Finset.univ.filter fun j : Fin (ts i) => ds i j = 1).card =
              (Finset.univ : Finset (Fin (ts i))).card := by
          have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (ts i)))
            (fun j => ds i j = 1)
          rw [Finset.card_univ, Fintype.card_fin] at hle ⊢
          omega
        intro j
        have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
        have hj : j ∈ Finset.univ.filter (fun j : Fin (ts i) => ds i j = 1) := by
          rw [hfilt]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hj).2
      have hlin : ∀ j : Fin (ts i), (Q i j).IsHomogeneous 1 := fun j => hds_one j ▸ hQi j
      have hmem := pderivMultiset_prod_linear_mem_span (Q i) hlin M
      rw [hMk, ← Finset.coe_image] at hmem
      exact hmem
    have hsup_dim : ∀ (F : Finset (Fin s)),
        FiniteDimensional K (↥(⨆ i ∈ F, W i)) ∧
        Module.finrank K (↥(⨆ i ∈ F, W i)) ≤ ∑ i ∈ F, Module.finrank K (W i) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        have hbot : (⨆ i ∈ (∅ : Finset (Fin s)), W i) = ⊥ := by simp
        rw [hbot]
        exact ⟨inferInstance, by simp⟩
      | @insert a F ha ih =>
        rw [Finset.iSup_insert, Finset.sum_insert ha]
        have := hW_fin a
        have := ih.1
        refine ⟨inferInstance, ?_⟩
        have hle := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ F, W i)
        omega
    have htot := hsup_dim Finset.univ
    have htot_eq : (⨆ i ∈ (Finset.univ : Finset (Fin s)), W i) = ⨆ i : Fin s, W i := by simp
    rw [htot_eq] at htot
    have := htot.1
    calc Module.finrank K
          (Submodule.span K (pderivSet k C.polynomial : Set (MvPolynomial (Fin (q * d)) K)))
        ≤ Module.finrank K ↥(⨆ i : Fin s, W i) := Submodule.finrank_mono hspan_le
      _ ≤ ∑ i : Fin s, Module.finrank K (W i) := htot.2
      _ ≤ ∑ _i : Fin s, d.choose k := Finset.sum_le_sum fun i _ => hW_dim i
      _ = s * d.choose k := by simp
  -- Step 2: Lower bound `d.choose k * q ^ k ≤ dim ⟨∂^k (rename e nwPoly)⟩`.
  have hpd_lb : d.choose k * q ^ k ≤
      Module.finrank K
        (Submodule.span K (pderivSet k C.polynomial : Set (MvPolynomial (Fin (q * d)) K))) := by
    let val : (Fin k → ZMod q) → Fin d → Fin q := fun c i =>
      ⟨(∑ j : Fin k, c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩
    let I := { S : Finset (Fin d) // S.card = k } × (Fin k → ZMod q)
    let monExp : I → Fin (q * d) →₀ ℕ := fun p =>
      ∑ i ∈ p.1.1ᶜ, Finsupp.single (e (i, val p.2 i)) 1
    have hprod_mon : ∀ (s : Finset (Fin d)) (g : Fin d → Fin (q * d)),
        (∏ i ∈ s, (X (g i) : MvPolynomial (Fin (q * d)) K)) =
          monomial (∑ i ∈ s, Finsupp.single (g i) 1) (1 : K) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, MvPolynomial.monomial_mul_monomial,
          one_mul]
    have hmon_eq : ∀ p : I,
        (∏ i ∈ p.1.1ᶜ, (X (e (i, val p.2 i)) : MvPolynomial (Fin (q * d)) K)) =
          monomial (monExp p) (1 : K) := fun p => hprod_mon p.1.1ᶜ (fun i => e (i, val p.2 i))
    have hmem_pd : ∀ p : I,
        monomial (monExp p) (1 : K) ∈ pderivSet k C.polynomial := by
      intro p
      rw [← hmon_eq p, mem_pderivSet_iff]
      refine ⟨p.1.1.val.map fun i => e (i, val p.2 i), ?_, ?_⟩
      · rw [Multiset.card_map, ← Finset.card_def, p.1.2]
      · rw [hC, nwPoly_eq_sum, map_sum, map_sum]
        have hterm : ∀ c' : Fin k → ZMod q,
            pderivMultiset (p.1.1.val.map fun i => e (i, val p.2 i))
              ((rename e) (∏ i : Fin d, (X (i, val c' i) : MvPolynomial (Fin d × Fin q) K))) =
            if c' = p.2 then ∏ i ∈ p.1.1ᶜ, (X (e (i, val p.2 i)) : MvPolynomial (Fin (q * d)) K)
            else 0 := by
          intro c'
          rw [map_prod]
          simp only [rename_X]
          rw [pderivMultiset_map_finset_prod_X e (val p.2) (val c') p.1.1]
          split_ifs with h1 h2 h2
          · subst h2; rfl
          · exfalso
            apply h2
            refine nw_eval_eq_of_eq_on_finset hdq (by rw [p.1.2]) fun i hi => ?_
            have hval := congrArg Fin.val (h1 i hi)
            exact ZMod.val_injective q hval
          · subst h2; exact absurd (fun _ _ => rfl) h1
          · rfl
        have hsum_eq :
            ∑ c' : Fin k → ZMod q,
              pderivMultiset (p.1.1.val.map fun i => e (i, val p.2 i))
                ((rename e) (∏ i : Fin d, (X (i, val c' i) : MvPolynomial (Fin d × Fin q) K))) =
            ∏ i ∈ p.1.1ᶜ, (X (e (i, val p.2 i)) : MvPolynomial (Fin (q * d)) K) := by
          rw [Finset.sum_congr rfl fun c' _ => hterm c', Finset.sum_ite_eq']
          simp
        exact hsum_eq
    have hmon_inj : Function.Injective monExp := by
      intro p₁ p₂ hpeq
      have hfs : ∀ (s : Finset (Fin d)) (g : Fin d → (Fin (q * d) →₀ ℕ)) (v : Fin (q * d)),
          (∑ j ∈ s, g j) v = ∑ j ∈ s, g j v := fun s g v => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      have heval : ∀ (p : I) (i : Fin d) (a : Fin q),
          monExp p (e (i, a)) = if i ∈ p.1.1ᶜ ∧ a = val p.2 i then 1 else 0 := by
        intro p i a
        dsimp only [monExp]
        rw [hfs]
        by_cases hi : i ∈ p.1.1ᶜ
        · rw [Finset.sum_eq_single i]
          · simp only [Finsupp.single_apply, hi, true_and]
            by_cases ha : a = val p.2 i
            · subst ha; simp
            · have hne : e (i, val p.2 i) ≠ e (i, a) := fun h =>
                ha (congrArg Prod.snd (e.injective h)).symm
              simp [hne, ha]
          · intro j _ hji
            have hne : e (j, val p.2 j) ≠ e (i, a) := fun h =>
              hji (congrArg Prod.fst (e.injective h))
            rw [Finsupp.single_eq_of_ne hne.symm]
          · intro hni; exact absurd hi hni
        · simp only [hi, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : e (j, val p.2 j) ≠ e (i, a) := fun h => by
            have := congrArg Prod.fst (e.injective h); subst this; exact hi hj
          rw [Finsupp.single_eq_of_ne hne.symm]
      have hS_compl : p₁.1.1ᶜ = p₂.1.1ᶜ := by
        ext i
        constructor
        · intro hi
          have h1 : monExp p₁ (e (i, val p₁.2 i)) = 1 := by rw [heval]; simp [hi]
          rw [hpeq, heval] at h1
          by_contra hni; simp [hni] at h1
        · intro hi
          have h2 : monExp p₂ (e (i, val p₂.2 i)) = 1 := by rw [heval]; simp [hi]
          rw [← hpeq, heval] at h2
          by_contra hni; simp [hni] at h2
      have hS_eq : p₁.1 = p₂.1 := Subtype.ext (compl_injective hS_compl)
      have hc_eq : p₁.2 = p₂.2 := by
        have hcompl_card : k ≤ p₁.1.1ᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin, p₁.1.2]; exact hdk_ge
        refine nw_eval_eq_of_eq_on_finset hdq hcompl_card fun i hi => ?_
        have h1 : monExp p₁ (e (i, val p₁.2 i)) = 1 := by rw [heval]; simp [hi]
        rw [hpeq, heval] at h1
        have ha : val p₁.2 i = val p₂.2 i := by
          by_contra hne; simp [hne] at h1
        exact ZMod.val_injective q (congrArg Fin.val ha)
      exact Prod.ext hS_eq hc_eq
    have hli : LinearIndependent K (fun p : I => monomial (monExp p) (1 : K)) := by
      have hbasis := (MvPolynomial.basisMonomials (Fin (q * d)) K).linearIndependent
      exact hbasis.comp monExp hmon_inj
    have hsub : Submodule.span K (Set.range fun p : I => monomial (monExp p) (1 : K)) ≤
        Submodule.span K (pderivSet k C.polynomial : Set (MvPolynomial (Fin (q * d)) K)) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨p, rfl⟩
      exact hmem_pd p
    have : FiniteDimensional K
        (Submodule.span K (pderivSet k C.polynomial : Set (MvPolynomial (Fin (q * d)) K))) :=
      FiniteDimensional.span_of_finite K (pderivSet k C.polynomial).finite_toSet
    have hcard_I : Fintype.card I = d.choose k * q ^ k := by
      dsimp only [I]
      rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card]
      have hsub_card : Fintype.card { S : Finset (Fin d) // S.card = k } = d.choose k := by
        have heq : Fintype.card { S : Finset (Fin d) // S.card = k } =
            (Finset.univ.powersetCard k : Finset (Finset (Fin d))).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
              invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hsub_card]
    calc d.choose k * q ^ k = Fintype.card I := hcard_I.symm
      _ = Module.finrank K (Submodule.span K (Set.range fun p : I => monomial (monExp p) (1 : K)))
        :=
          (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank K
            (Submodule.span K (pderivSet k C.polynomial : Set (MvPolynomial (Fin (q * d)) K))) :=
          Submodule.finrank_mono hsub
  have hcomb : d.choose k * q ^ k ≤ s * d.choose k := hpd_lb.trans hpd_ub
  rw [mul_comm s (d.choose k)] at hcomb
  have hqks : q ^ k ≤ s := Nat.le_of_mul_le_mul_left hcomb (Nat.choose_pos hkd)
  exact hqks.trans hs_le

/-- **Theorem 4.11 (`Δ ≥ 2`)** (`thm:final-lb-nw`, `sec_low_depth_lb.tex:293-310`): for `Δ ≥ 2`,
`120 ≤ d ≤ (1/150) (log₂ n / log₂ log₂ n)²`, `20 ≤ lowDepthTau d Δ`, prime
`n / (2 d) ≤ q ≤ n / d`, and `k = lowDepthK d Δ`, any homogeneous formula `C` of product-depth
`≤ Δ` computing `rename e (nwPoly K q d k)` over any field `K` has
`((1244160 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (4 * d)) ^ (d^{2^{1 - Δ}} / 120) ≤ C.nodeCount`. -/
theorem low_depth_homog_formula_nw_lb {n q d Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hτ : 20 ≤ lowDepthTau d Δ)
    (hq_prime : q.Prime) (hq_lo : n / (2 * d) ≤ q) (hq_hi : q ≤ n / d)
    (e : Fin d × Fin q ≃ Fin (q * d))
    (C : SPFormula K (q * d))
    (hC : C.polynomial = rename e (@nwPoly K _ q d (lowDepthK d Δ) ⟨hq_prime.ne_zero⟩))
    (hhom : IsHomogeneousFormula C) (hpd : C.productDepth ≤ Δ) :
    ((1244160 : ℝ) ^ d)⁻¹ *
        ((n : ℝ) / (4 * (d : ℝ))) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120) ≤
      (C.nodeCount : ℝ) := by
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  set k := lowDepthK d Δ
  let N := q * d
  have hk_bds := lowDepthK_bounds (by omega : 1 ≤ Δ) hτ
  have hk1 : 1 ≤ k := by
    have : (30 : ℝ) ≤ k := by linarith [hk_bds.1, show (120 : ℝ) ≤ d by exact_mod_cast hd_lo]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have hk_lo : d ≤ 30 * k := by
    have : (d : ℝ) ≤ 4 * (k : ℝ) := by linarith [hk_bds.1]
    have h4 : d ≤ 4 * k := by exact_mod_cast this
    omega
  have hk_hi : (k : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8 :=
    lowDepthK_le_half_sub_sqrt_div_eight hΔ hτ
  have hkd : k < d := by
    have : (2 * k : ℝ) ≤ d := by linarith [hk_bds.2]
    have h2 : 2 * k ≤ d := by exact_mod_cast this
    omega
  have hd4 : d ^ 4 ≤ n := deg_pow_four_le_n hd_lo hd_hi
  have hN_lo : n ≤ 4 * N := by
    have hdiv : n ≤ 2 * d * (n / (2 * d)) + 2 * d := by
      have := Nat.div_add_mod n (2 * d)
      have hmod := Nat.mod_lt n (show 0 < 2 * d by omega)
      omega
    have h1 : 2 * d * (n / (2 * d)) ≤ 2 * N := by
      calc 2 * d * (n / (2 * d)) ≤ 2 * d * q := Nat.mul_le_mul_left _ hq_lo
        _ = 2 * N := by dsimp only [N]; ring
    have h2d_le : 2 * d ≤ 2 * N := by
      have hq1 : 1 ≤ q := hq_prime.one_le
      calc 2 * d = 2 * (1 * d) := by ring
        _ ≤ 2 * (q * d) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d hq1)
    omega
  have hN_hi : N ≤ n := by
    calc N = q * d := rfl
      _ ≤ (n / d) * d := Nat.mul_le_mul_right d hq_hi
      _ ≤ n := Nat.div_mul_le_self n d
  obtain ⟨_, hn₀_le_N_div, _, _⟩ := nw_param_bounds hd_lo hd_hi hN_lo hN_hi hk_lo hk_hi
  have hn₀_le_N :
      2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) ≤ (N : ℝ) := by
    refine hn₀_le_N_div.trans (div_le_self (Nat.cast_nonneg N) ?_)
    have : (120 : ℝ) ≤ d := by exact_mod_cast hd_lo
    linarith
  have hdn₀ : (d : ℝ) ≤
      2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) := by
    have hd_le_2dk : (d : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) := by
      have : (2 * k : ℝ) ≤ d := by linarith [hk_bds.2]
      have h2 : 2 * k ≤ d := by exact_mod_cast this
      exact_mod_cast (show d ≤ 2 * (d - k) by omega)
    have hNk_ge1 : (1 : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
      have hk_le_N : k ≤ N := by
        have hq1 : 1 ≤ q := hq_prime.one_le
        calc k ≤ d := hkd.le
          _ = 1 * d := (one_mul d).symm
          _ ≤ q * d := Nat.mul_le_mul_right d hq1
      rw [one_le_div (by exact_mod_cast (show 0 < k by omega))]
      exact_mod_cast hk_le_N
    have hrpow_ge1 : (1 : ℝ) ≤ ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) :=
      Real.one_le_rpow hNk_ge1 (by positivity)
    calc (d : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) * 1 := by linarith
      _ ≤ 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity)
  have hC_deg : C.polynomial.IsHomogeneous d := by
    rw [hC]; exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_nwPoly K q d k)
  obtain ⟨s, ts, ds, Q, hs_le, hdecomp, hspec⟩ :=
    low_depth_formula_high_residue (by omega : 1 ≤ Δ) hτ C hhom hpd hC_deg
  have hSP := nwPoly_hard_sp (K := K) hd_lo hd_hi hq_prime hq_lo hq_hi hk_lo hk_hi e
  dsimp only at hSP
  have hlb := high_residue_sp_size_lb hk1 hkd hdn₀ hn₀_le_N (by norm_num : (1 : ℝ) ≤ 2)
    (by positivity : (0 : ℝ) < ((360 : ℝ) ^ d)⁻¹)
    (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120) le_rfl
    (fun i j => (hspec i).1 j) (fun i j => (hspec i).2.1 j)
    (fun i => (hspec i).2.2.1) (fun i => (hspec i).2.2.2) (hC.symm.trans hdecomp) hSP
  have hconst : ((360 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ = ((1244160 : ℝ) ^ d)⁻¹ := by
    rw [← mul_inv, ← mul_pow]; norm_num
  have hratio_ge : (n : ℝ) / (4 * (d : ℝ)) ≤ (N : ℝ) / (d : ℝ) := by
    rw [div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
    have hNR : (n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hN_lo
    linarith
  have hs_C : (s : ℝ) ≤ (C.nodeCount : ℝ) := by exact_mod_cast hs_le
  calc ((1244160 : ℝ) ^ d)⁻¹ *
          ((n : ℝ) / (4 * (d : ℝ))) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120)
      ≤ ((360 : ℝ) ^ d)⁻¹ * ((1728 * 2 : ℝ) ^ d)⁻¹ *
          ((N : ℝ) / (d : ℝ)) ^ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120) := by
        rw [hconst]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hratio_ge (by positivity)) (by positivity)
    _ ≤ (s : ℝ) := hlb
    _ ≤ (C.nodeCount : ℝ) := hs_C

/-- **Formalization Note #2 (`NW` at `Δ = 1` requires `d ≤ q`)**: for any prime `q` and any
`d, k : ℕ`, every degree-`< k` polynomial over `ZMod q` induces one of at most `q ^ q` evaluation
functions `ZMod q → ZMod q`. Hence `nwPoly K q d k` is computed by a homogeneous formula of
product-depth `≤ 1` and `nodeCount = (d + 1) * q ^ q + 1`. -/
theorem nw_depth_one_small_q_formula {q d k : ℕ} (hq_prime : q.Prime)
    (e : Fin d × Fin q ≃ Fin (q * d)) :
    ∃ C : SPFormula K (q * d),
      IsHomogeneousFormula C ∧
      C.productDepth ≤ 1 ∧
      C.polynomial = rename e (@nwPoly K _ q d k ⟨hq_prime.ne_zero⟩) ∧
      C.nodeCount = (d + 1) * q ^ q + 1 := by
  classical
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  let fnOf : (Fin k → ZMod q) → (ZMod q → ZMod q) := fun c x =>
    ∑ j : Fin k, c j * x ^ (j : ℕ)
  let eqF : (ZMod q → ZMod q) ≃ Fin (q ^ q) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, ZMod.card])
  let coeffOf : Fin (q ^ q) → K := fun u =>
    ((Finset.univ.filter fun c : Fin k → ZMod q => eqF (fnOf c) = u).card : K)
  let termOf : Fin (q ^ q) → SPFormula K (q * d) := fun u =>
    SPFormula.mul fun i : Fin d =>
      .input (e (i, ⟨(eqF.symm u ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩))
  let C : SPFormula K (q * d) := SPFormula.add coeffOf termOf
  have hterm_poly : ∀ u : Fin (q ^ q),
      (termOf u).polynomial =
        ∏ i : Fin d,
          (X (e (i, ⟨(eqF.symm u ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩)) :
            MvPolynomial (Fin (q * d)) K) := by
    intro u
    dsimp only [termOf]
    rw [SPFormula.polynomial_mul]
    exact Finset.prod_congr rfl fun i _ => SPFormula.polynomial_input _
  have hpoly : C.polynomial = rename e (nwPoly K q d k) := by
    rw [SPFormula.polynomial_add, nwPoly_eq_sum, map_sum]
    simp_rw [hterm_poly, map_prod, rename_X]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin k → ZMod q)))
      (t := (Finset.univ : Finset (Fin (q ^ q))))
      (g := fun c => eqF (fnOf c))
      (f := fun c => ∏ i : Fin d,
        (X (e (i, ⟨(fnOf c ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩)) :
          MvPolynomial (Fin (q * d)) K))
      (fun _ _ => Finset.mem_univ _)
    rw [← hpart]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin k → ZMod q => eqF (fnOf c) = u),
        (∏ i : Fin d,
          (X (e (i, ⟨(fnOf c ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩)) :
            MvPolynomial (Fin (q * d)) K)) =
        ∏ i : Fin d,
          (X (e (i, ⟨(eqF.symm u ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩)) :
            MvPolynomial (Fin (q * d)) K) := by
      intro c hc
      have hfu : fnOf c = eqF.symm u := by
        have := (Finset.mem_filter.mp hc).2
        rw [← this, eqF.symm_apply_apply]
      rw [hfu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← C_eq_natCast]
  have hhom : IsHomogeneousFormula C := by
    refine ⟨⟨d, ?_⟩, fun u => ⟨⟨d, ?_⟩, fun i => isHomogeneousFormula_input _⟩⟩
    · rw [hpoly]; exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_nwPoly K q d k)
    · rw [hterm_poly]
      simpa using IsHomogeneous.prod Finset.univ
        (fun i : Fin d =>
          (X (e (i, ⟨(eqF.symm u ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩)) :
            MvPolynomial (Fin (q * d)) K))
        (fun _ => 1) fun _ _ => isHomogeneous_X K _
  have hpd : C.productDepth ≤ 1 := by
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun u _ => ?_
    dsimp only [termOf]
    rw [SPFormula.productDepth_mul]
    have h0 : Finset.univ.sup (fun i : Fin d =>
        SPFormula.productDepth
          ((Cslib.Circuits.Formula.input
            (e (i, ⟨(eqF.symm u ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩))) :
            SPFormula K (q * d))) = 0 := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) (Nat.zero_le _)
      rw [SPFormula.productDepth_input]
    omega
  have hnc : C.nodeCount = (d + 1) * q ^ q + 1 := by
    dsimp only [C, termOf]
    rw [Cslib.Circuits.Formula.nodeCount_gate]
    have hterm_nc : ∀ u : Fin (q ^ q),
        (SPFormula.mul (K := K) (n := q * d) fun i : Fin d =>
          .input (e (i, ⟨(eqF.symm u ((i : ℕ) : ZMod q)).val, ZMod.val_lt _⟩))).nodeCount =
        d + 1 := by
      intro u
      rw [Cslib.Circuits.Formula.nodeCount_gate]
      simp [Cslib.Circuits.Formula.nodeCount]
    simp [hterm_nc]
    ring
  exact ⟨C, hhom, hpd, hpoly, hnc⟩

/-- **Formalization Note #2 (Concrete counterexample when `d > q`)**: at `q = 2`, `d = 20`,
`k = (d - 1) / 2 = 9` (with `n = 40`, `q = n / d = 2`), `NW_{2, 20, 9}` has a homogeneous
product-depth `≤ 1` formula of `nodeCount = 85 < 512 = q ^ k`, refuting the unrestricted `q < d`
case of Theorem 4.11 (`Δ = 1`, `sec_low_depth_lb.tex:295`). -/
theorem nw_depth_one_counterexample_small_q (e : Fin 20 × Fin 2 ≃ Fin (2 * 20)) :
    ∃ C : SPFormula K (2 * 20),
      IsHomogeneousFormula C ∧
      C.productDepth ≤ 1 ∧
      C.polynomial = rename e (@nwPoly K _ 2 20 ((20 - 1) / 2) ⟨by decide⟩) ∧
      C.nodeCount < 2 ^ ((20 - 1) / 2) := by
  obtain ⟨C, hhom, hpd, hpoly, hnc⟩ :=
    nw_depth_one_small_q_formula (K := K) (d := 20) (k := (20 - 1) / 2) Nat.prime_two e
  exact ⟨C, hhom, hpd, hpoly, by rw [hnc]; decide⟩

end Theorem411

end Papers.arxiv_2211_07691
