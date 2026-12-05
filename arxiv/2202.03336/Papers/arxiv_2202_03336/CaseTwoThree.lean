module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03336.Nodal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Nodal Uniqueness and Reconstruction in Cases (ii) and (iii) (`arXiv:2202.03336`)

This module formalizes Sections 3.2 and 3.3 of `main.tex`
(`arXiv:2202.03336`), proving uniqueness, explicit potential and boundary-coefficient
reconstruction, and worked examples for the nonlocal Sturm–Liouville problem with one Dirichlet
endpoint:

* **Case (ii) (`h = ∞, H ∈ ℝ`)**: nodal limits along `m ≡ 0` and `m ≡ 1` modulo `2 ξ₁.den`,
  uniqueness of `meanZeroPot q` (and of `q` when `∫₀¹ q = 0`), `H`, and `γ₁` for `ξ₁ ∈ (0, 1) ∩ ℚ`,
  reconstruction of `meanZeroPot q` (or `q`) and `γ₁ sin(π ξ₁ / 2) - H` from the `m ≡ 0` limit
  function `g`, and Example 2 (`q(x) = cos(π x) + x - 1/2`, `H = 2`, `γ₁ = 3`, `ξ₁ = 2/5`).
* **Case (iii) (`h ∈ ℝ, H = ∞`)**: nodal limits along `m ≡ 0` and `m ≡ 1` modulo `2 ξ₀.den`,
  uniqueness of `meanZeroPot q` (and of `q` when `∫₀¹ q = 0`), `h`, and `γ₀` for `ξ₀ ∈ (0, 1) ∩ ℚ`,
  reconstruction of `meanZeroPot q` (or `q`) and `γ₀ cos(π ξ₀ / 2) - h` from the `m ≡ 0` limit
  function `ψ`, and Example 3 (`q(x) = sin(π x) - 2/π`, `h = 1`, `γ₀ = 2`, `ξ₀ = 2/3`).

## Main declarations

* `Papers.arxiv_2202_03336.caseTwoPeriod`, `Papers.arxiv_2202_03336.caseTwoLimitFn`,
  `Papers.arxiv_2202_03336.caseTwoLimitFnOdd`,
  `Papers.arxiv_2202_03336.caseTwoLimitFn_deriv_reconstruction`: Case (ii) period, even/odd limit
  functions, and derivative potential reconstruction.
* `Papers.arxiv_2202_03336.tendsto_caseTwo_even`,
  `Papers.arxiv_2202_03336.tendsto_caseTwo_odd`: Case (ii) nodal limits along `m ≡ 0, 1`.
* `Papers.arxiv_2202_03336.theorem2_shift`, `Papers.arxiv_2202_03336.theorem2`,
  `Papers.arxiv_2202_03336.theorem2_reconstruction`: Theorem 2 uniqueness and reconstruction.
* `Papers.arxiv_2202_03336.ex2Pot`, `Papers.arxiv_2202_03336.ex2_nodal_asymp`,
  `Papers.arxiv_2202_03336.example2`, `Papers.arxiv_2202_03336.example2_theorem2_nonvacuous`:
  Example 2 and joint intended-domain non-vacuity.
* `Papers.arxiv_2202_03336.caseThreePeriod`, `Papers.arxiv_2202_03336.caseThreeLimitFn`,
  `Papers.arxiv_2202_03336.caseThreeLimitFnOdd`,
  `Papers.arxiv_2202_03336.caseThreeLimitFn_deriv_reconstruction`: Case (iii) period, even/odd
  limit functions, and derivative potential reconstruction.
* `Papers.arxiv_2202_03336.tendsto_caseThree_even`,
  `Papers.arxiv_2202_03336.tendsto_caseThree_odd`: Case (iii) nodal limits along `m ≡ 0, 1`.
* `Papers.arxiv_2202_03336.theorem3_shift`, `Papers.arxiv_2202_03336.theorem3`,
  `Papers.arxiv_2202_03336.theorem3_reconstruction`: Theorem 3 uniqueness and reconstruction.
* `Papers.arxiv_2202_03336.ex3Pot`, `Papers.arxiv_2202_03336.ex3_nodal_asymp`,
  `Papers.arxiv_2202_03336.example3`, `Papers.arxiv_2202_03336.example3_theorem3_nonvacuous`:
  Example 3 and joint intended-domain non-vacuity.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Sections 3.2 and 3.3
  (`lines 754–920`): Theorem 2 (`lines 783–793`), Example 2 (`lines 795–833`), Theorem 3
  (`lines 864–878`), and Example 3 (`lines 880–920`).

## Formalization Notes

* `main.tex:784` (Theorem 2) and `main.tex:865` (Theorem 3) assume an arbitrary dense nodal
  subset `X₀`, whereas density along `m ≡ 0` modulo `2 ξᵢ.den` alone determines only
  `γ₁ sin(π ξ₁ / 2) - H` (resp. `γ₀ cos(π ξ₀ / 2) - h`); adding the odd congruence class
  `m ≡ 1` (`IsDenseNodalMod ... 1`) yields uniqueness of `(H, γ₁)` (resp. `(h, γ₀)`).
* Without `∫₀¹ q = 0`, nodal data determine `meanZeroPot q` rather than `q` (`theorem2_shift`,
  `theorem3_shift`), and `main.tex:777, 857` specialize `Q(1) = 0` under `∫₀¹ q = 0`.
* `main.tex:774, 823` write `j / (m + 1/2)` using 1-based zero indexing, matching
  `(j + 1) / (m + 1/2)` for 0-based `j : Fin m`.
* `main.tex:868` writes `\widetilde{γ}_0` for `γ_0` in the reconstruction formula, and
  `main.tex:910` writes `x_m^j - j / m` instead of `x_m^j - (j + 1/2) / (m + 1/2)`.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Shared Analytic and Trigonometric Helpers -/

section Helpers

private lemma sturmHalfInt_clamp_eq {q : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, ODE.sturmClampPot q u = ODE.sturmHalfInt q s := by
  rw [ODE.sturmHalfInt_def]; congr 1
  exact intervalIntegral.integral_congr fun u hu ↦ ODE.sturmClampPot_of_mem q
    ⟨(uIcc_of_le hs.1 ▸ hu).1, (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩

private lemma hasDerivWithinAt_sturmHalfInt {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (ODE.sturmHalfInt q) ((1 / 2 : ℝ) * q t) (Icc 0 1) t := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, ODE.sturmClampPot q u
  have hc := ODE.continuous_sturmClampPot hq
  have hg : HasDerivAt g ((1 / 2 : ℝ) * ODE.sturmClampPot q t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (1 / 2 : ℝ)
  have hg' : HasDerivWithinAt g ((1 / 2 : ℝ) * q t) (Icc 0 1) t :=
    ODE.sturmClampPot_of_mem q ht ▸ hg.hasDerivWithinAt
  exact hg'.congr (fun s hs ↦ (sturmHalfInt_clamp_eq hs).symm) (sturmHalfInt_clamp_eq ht).symm

private lemma exists_sturmHalfInt_lipschitz {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ L ≥ (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |ODE.sturmHalfInt q u - ODE.sturmHalfInt q v| ≤ L * |u - v| := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have hM_nn : 0 ≤ M := (norm_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M / 2, by positivity, fun u hu v hv ↦ ?_⟩
  rw [ODE.sturmHalfInt_def, ODE.sturmHalfInt_def, ← mul_sub]
  have huv_int : IntervalIntegrable q MeasureTheory.volume v u :=
    (hq.mono (uIcc_subset_Icc hv hu)).intervalIntegrable
  have hv_int : IntervalIntegrable q MeasureTheory.volume 0 v :=
    (hq.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc_right hv.2)).intervalIntegrable
  have hsub : (∫ t in (0 : ℝ)..u, q t) - ∫ t in (0 : ℝ)..v, q t = ∫ t in v..u, q t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hv_int huv_int]
  have hint : ‖∫ t in v..u, q t‖ ≤ M * |u - v| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hM t (uIcc_subset_Icc hv hu (uIoc_subset_uIcc ht))
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith [show |∫ t in v..u, q t| ≤ M * |u - v| by simpa only [Real.norm_eq_abs] using hint]

private lemma meanZeroPot_eqOn_of_sturmHalfInt_eq {q q' : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq' : ContinuousOn q' (Icc 0 1))
    (hQ : ∀ x ∈ Icc (0 : ℝ) 1,
      ODE.sturmHalfInt (meanZeroPot q) x = ODE.sturmHalfInt (meanZeroPot q') x) :
    EqOn (meanZeroPot q) (meanZeroPot q') (Icc 0 1) := fun x hx ↦ by
  have hd1 := hasDerivWithinAt_sturmHalfInt (continuousOn_meanZeroPot hq) hx
  have hd2 := (hasDerivWithinAt_sturmHalfInt (continuousOn_meanZeroPot hq') hx).congr
    (fun s hs ↦ hQ s hs) (hQ x hx)
  have huniq := (uniqueDiffOn_Icc_zero_one x hx).eq hd1 hd2
  linarith [show (1 / 2 : ℝ) * meanZeroPot q x = (1 / 2 : ℝ) * meanZeroPot q' x by
    simpa using congrArg (· (1 : ℝ)) huniq]

private lemma tendsto_nodal_scaled_limit {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x A B C : ℝ} (hC : 0 ≤ C) (hx : x ∈ Icc (0 : ℝ) 1)
    {idx : ℕ → ℕ} (hidx : Tendsto idx atTop atTop) {x_seq a : ℕ → ℝ}
    (hx_mem : ∀ᶠ k in atTop, x_seq k ∈ Icc (0 : ℝ) 1)
    (ha_bd : ∀ᶠ k in atTop, |a k| ≤ 1)
    (hx_lim : Tendsto x_seq atTop (𝓝 x))
    (hasymp : ∀ᶠ k in atTop, 1 ≤ idx k ∧
      |x_seq k - (a k + (A * a k + ODE.sturmHalfInt q (x_seq k) + B) /
        (((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2))| ≤ C / (idx k : ℝ) ^ 3) :
    Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 * (x_seq k - a k))
      atTop (𝓝 (A * x + ODE.sturmHalfInt q x + B)) := by
  obtain ⟨L, hL, hLip⟩ := exists_sturmHalfInt_lipschitz hq
  have hQ_bd : ∀ t ∈ Icc (0 : ℝ) 1, |ODE.sturmHalfInt q t| ≤ L := fun t ht ↦ by
    have h1 := hLip t ht 0 ⟨le_rfl, zero_le_one⟩
    rw [ODE.sturmHalfInt_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_of_le_one_right hL ht.2)
  have hidx_r : Tendsto (fun k ↦ (idx k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hidx
  have hrem_err : ∀ᶠ k in atTop,
      |((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 * (x_seq k - a k) -
          (A * a k + ODE.sturmHalfInt q (x_seq k) + B)| ≤
        (4 * π ^ 2 * C) / (idx k : ℝ) := by
    filter_upwards [hasymp] with k ⟨hn1, hk_as⟩
    have hn_pos : (0 : ℝ) < idx k := Nat.cast_pos.2 hn1
    have hs_pos : 0 < ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 := by positivity
    have hs_ub : ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 ≤ 4 * π ^ 2 * (idx k : ℝ) ^ 2 := by
      have hhalf : (idx k : ℝ) + 1 / 2 ≤ 2 * (idx k : ℝ) := by
        linarith [Nat.one_le_cast (α := ℝ).2 hn1]
      nlinarith [pow_le_pow_left₀ (by positivity) hhalf 2, sq_nonneg π]
    have hid : ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 * (x_seq k - a k) -
          (A * a k + ODE.sturmHalfInt q (x_seq k) + B) =
        (((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2) *
          (x_seq k - (a k + (A * a k + ODE.sturmHalfInt q (x_seq k) + B) /
            (((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2))) := by field_simp [hs_pos.ne']; ring
    rw [hid, abs_mul, abs_of_pos hs_pos]
    exact (mul_le_mul hs_ub hk_as (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hrem_zero : Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 * (x_seq k - a k) -
      (A * a k + ODE.sturmHalfInt q (x_seq k) + B)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hrem_err
      (by simpa only [zero_div] using (tendsto_const_nhds (x := 4 * π ^ 2 * C)).div_atTop hidx_r)
  have hxa_bd : ∀ᶠ k in atTop,
      |x_seq k - a k| ≤ (C + (|A| + L + |B|) / π ^ 2) / (idx k : ℝ) := by
    filter_upwards [hasymp, hx_mem, ha_bd] with k ⟨hn1, hk_as⟩ hxm hak
    have hn_pos : (0 : ℝ) < idx k := Nat.cast_pos.2 hn1
    have hn1_r : (1 : ℝ) ≤ idx k := Nat.one_le_cast.2 hn1
    have hs_ge : (idx k : ℝ) ^ 2 * π ^ 2 ≤ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 := by gcongr; linarith
    have hnum : |A * a k + ODE.sturmHalfInt q (x_seq k) + B| ≤ |A| + L + |B| := by
      have hAa : |A * a k| ≤ |A| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hak
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hAa (hQ_bd _ hxm))) le_rfl)
    have hn_sq : (idx k : ℝ) * π ^ 2 ≤ (idx k : ℝ) ^ 2 * π ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg π)
    have ht2 : |(A * a k + ODE.sturmHalfInt q (x_seq k) + B) /
          (((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2)| ≤ ((|A| + L + |B|) / π ^ 2) / (idx k : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2)]
      exact ((div_le_div₀ (by positivity) hnum (by positivity) hs_ge).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hn_sq)).trans_eq (by ring)
    have hC_le : C / (idx k : ℝ) ^ 3 ≤ C / (idx k : ℝ) :=
      div_le_div_of_nonneg_left hC hn_pos (by nlinarith)
    rw [show x_seq k - a k =
      (x_seq k - (a k + (A * a k + ODE.sturmHalfInt q (x_seq k) + B) /
        (((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2))) +
      (A * a k + ODE.sturmHalfInt q (x_seq k) + B) /
        (((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hk_as.trans hC_le) ht2).trans_eq (by ring))
  have hxa_zero : Tendsto (fun k ↦ x_seq k - a k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hxa_bd
      (by simpa only [zero_div] using
        (tendsto_const_nhds (x := C + (|A| + L + |B|) / π ^ 2)).div_atTop hidx_r)
  have ha_lim : Tendsto a atTop (𝓝 x) := by
    simpa only [sub_zero, sub_sub_cancel] using hx_lim.sub hxa_zero
  have hQ_zero : Tendsto (fun k ↦ ODE.sturmHalfInt q (x_seq k) - ODE.sturmHalfInt q x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hx_mem.mono fun k hxm ↦ by simpa only [Real.norm_eq_abs] using hLip _ hxm _ hx) ?_
    have hsub : Tendsto (fun k ↦ |x_seq k - x|) atTop (𝓝 0) := by
      simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.1 hx_lim
    simpa only [mul_zero] using hsub.const_mul L
  have hQ_lim : Tendsto (fun k ↦ ODE.sturmHalfInt q (x_seq k))
      atTop (𝓝 (ODE.sturmHalfInt q x)) := by
    simpa only [zero_add, sub_add_cancel] using hQ_zero.add_const (ODE.sturmHalfInt q x)
  simpa only [zero_add, sub_add_cancel] using
    hrem_zero.add (((ha_lim.const_mul A).add hQ_lim).add_const B)

private lemma neg_one_pow_and_phase_even {m : ℕ} {ξ : ℚ} (hm : m % (2 * ξ.den) = 0) :
    (-1 : ℝ) ^ m = 1 ∧
      ∃ k : ℤ, ((m : ℝ) + 1 / 2) * π * (ξ : ℝ) = π * (ξ : ℝ) / 2 + (k : ℝ) * (2 * π) := by
  let q₀ : ℕ := m / (2 * ξ.den)
  have hm_eq : m = 2 * ξ.den * q₀ := by
    have hdiv := Nat.div_add_mod m (2 * ξ.den); rw [hm, add_zero] at hdiv; exact hdiv.symm
  refine ⟨by rw [hm_eq, mul_assoc, pow_mul]; norm_num, (q₀ : ℤ) * ξ.num, ?_⟩
  have hm_r : (m : ℝ) = 2 * (ξ.den : ℝ) * (q₀ : ℝ) := by exact_mod_cast hm_eq
  rw [hm_r, Rat.cast_def]; push_cast; field_simp [Nat.cast_ne_zero.2 ξ.den_nz]; ring

private lemma neg_one_pow_and_phase_odd {m : ℕ} {ξ : ℚ} (hm : m % (2 * ξ.den) = 1) :
    (-1 : ℝ) ^ m = -1 ∧
      ∃ k : ℤ, ((m : ℝ) + 1 / 2) * π * (ξ : ℝ) = 3 * π * (ξ : ℝ) / 2 + (k : ℝ) * (2 * π) := by
  let q₀ : ℕ := m / (2 * ξ.den)
  have hm_eq : m = 2 * ξ.den * q₀ + 1 := by
    have hdiv := Nat.div_add_mod m (2 * ξ.den); rw [hm] at hdiv; exact hdiv.symm
  refine ⟨by rw [hm_eq, pow_add, mul_assoc, pow_mul]; norm_num, (q₀ : ℤ) * ξ.num, ?_⟩
  have hm_r : (m : ℝ) = 2 * (ξ.den : ℝ) * (q₀ : ℝ) + 1 := by exact_mod_cast hm_eq
  rw [hm_r, Rat.cast_def]; push_cast; field_simp [Nat.cast_ne_zero.2 ξ.den_nz]; ring

private lemma sin_pi_rat_pos {ξ : ℚ} (hξ : ξ ∈ Ioo (0 : ℚ) 1) :
    0 < Real.sin (π * (ξ : ℝ)) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by exact_mod_cast hξ.1))
    (by have hlt : (ξ : ℝ) < 1 := by exact_mod_cast hξ.2
        nlinarith [Real.pi_pos])

private lemma sin_half_pi_rat_pos {ξ : ℚ} (hξ : ξ ∈ Ioo (0 : ℚ) 1) :
    0 < Real.sin (π * (ξ : ℝ) / 2) :=
  Real.sin_pos_of_pos_of_lt_pi
    (by have hgt : (0 : ℝ) < ξ := by exact_mod_cast hξ.1
        positivity)
    (by have hlt : (ξ : ℝ) < 1 := by exact_mod_cast hξ.2
        nlinarith [Real.pi_pos])

private lemma cos_half_pi_rat_pos {ξ : ℚ} (hξ : ξ ∈ Ioo (0 : ℚ) 1) :
    0 < Real.cos (π * (ξ : ℝ) / 2) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by have hgt : (0 : ℝ) < ξ := by exact_mod_cast hξ.1
        nlinarith [Real.pi_pos],
     by have hlt : (ξ : ℝ) < 1 := by exact_mod_cast hξ.2
        nlinarith [Real.pi_pos]⟩

private lemma sin_half_add_sin_three_half_pos {ξ : ℚ} (hξ : ξ ∈ Ioo (0 : ℚ) 1) :
    0 < Real.sin (π * (ξ : ℝ) / 2) + Real.sin (3 * π * (ξ : ℝ) / 2) := by
  have hid : Real.sin (π * (ξ : ℝ) / 2) + Real.sin (3 * π * (ξ : ℝ) / 2) =
      2 * Real.sin (π * (ξ : ℝ)) * Real.cos (π * (ξ : ℝ) / 2) := by
    conv_lhs => arg 1; rw [show π * (ξ : ℝ) / 2 = π * (ξ : ℝ) - π * (ξ : ℝ) / 2 by ring]
    rw [show 3 * π * (ξ : ℝ) / 2 = π * (ξ : ℝ) + π * (ξ : ℝ) / 2 by ring, Real.sin_sub,
      Real.sin_add]; ring
  rw [hid]; exact mul_pos (mul_pos (by norm_num) (sin_pi_rat_pos hξ)) (cos_half_pi_rat_pos hξ)

private lemma cos_half_sub_cos_three_half_pos {ξ : ℚ} (hξ : ξ ∈ Ioo (0 : ℚ) 1) :
    0 < Real.cos (π * (ξ : ℝ) / 2) - Real.cos (3 * π * (ξ : ℝ) / 2) := by
  have hid : Real.cos (π * (ξ : ℝ) / 2) - Real.cos (3 * π * (ξ : ℝ) / 2) =
      2 * Real.sin (π * (ξ : ℝ)) * Real.sin (π * (ξ : ℝ) / 2) := by
    conv_lhs => arg 1; rw [show π * (ξ : ℝ) / 2 = π * (ξ : ℝ) - π * (ξ : ℝ) / 2 by ring]
    rw [show 3 * π * (ξ : ℝ) / 2 = π * (ξ : ℝ) + π * (ξ : ℝ) / 2 by ring, Real.cos_sub,
      Real.cos_add]; ring
  rw [hid]; exact mul_pos (mul_pos (by norm_num) (sin_pi_rat_pos hξ)) (sin_half_pi_rat_pos hξ)

private lemma nodal_halfInt_grid_replace {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |ODE.sturmHalfInt q u - ODE.sturmHalfInt q v| ≤ L * |u - v|)
    {n : ℕ} (hn1 : 1 ≤ n) {x a A B M_A M_B C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hx : x ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hA : |A| ≤ M_A) (hB : |B| ≤ M_B)
    (hasymp : |x - (a + (A * a + ODE.sturmHalfInt q x + B) /
      (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))| ≤ C₀ / (n : ℝ) ^ 3) :
    |x - (a + (A * a + ODE.sturmHalfInt q a + B) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))| ≤
      (C₀ + (L * ((M_A + L + M_B) / π ^ 2 + C₀)) / π ^ 2) / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hM_A : 0 ≤ M_A := (abs_nonneg A).trans hA
  have hM_B : 0 ≤ M_B := (abs_nonneg B).trans hB
  have hs_ge : (n : ℝ) ^ 2 * π ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2 := by gcongr; linarith
  have hQ_bd : |ODE.sturmHalfInt q x| ≤ L := by
    have h0 := hLip x hx 0 ⟨le_rfl, zero_le_one⟩
    rw [ODE.sturmHalfInt_zero, sub_zero, sub_zero, abs_of_nonneg hx.1] at h0
    exact h0.trans (mul_le_of_le_one_right hL hx.2)
  have hnum_bd : |A * a + ODE.sturmHalfInt q x + B| ≤ M_A + L + M_B := by
    have hAa : |A * a| ≤ M_A := by
      rw [abs_mul, abs_of_nonneg ha.1]
      exact (mul_le_mul hA ha.2 ha.1 hM_A).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hAa hQ_bd)) hB)
  have hxa_le : |x - a| ≤ ((M_A + L + M_B) / π ^ 2 + C₀) / (n : ℝ) ^ 2 := by
    have ht : |(A * a + ODE.sturmHalfInt q x + B) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)| ≤
        ((M_A + L + M_B) / π ^ 2) / (n : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)]
      exact (div_le_div₀ (by positivity) hnum_bd (by positivity) hs_ge).trans_eq (by ring)
    have hC_le : C₀ / (n : ℝ) ^ 3 ≤ C₀ / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hC₀ (sq_pos_of_pos hn_pos) (by nlinarith)
    have hid : x - a = (x - (a + (A * a + ODE.sturmHalfInt q x + B) /
        (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))) +
        (A * a + ODE.sturmHalfInt q x + B) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add (hasymp.trans hC_le) ht).trans_eq (by ring))
  have hQ_diff : |(ODE.sturmHalfInt q x - ODE.sturmHalfInt q a) /
        (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)| ≤
      ((L * ((M_A + L + M_B) / π ^ 2 + C₀)) / π ^ 2) / (n : ℝ) ^ 3 := by
    have hnum : |ODE.sturmHalfInt q x - ODE.sturmHalfInt q a| ≤
        (L * ((M_A + L + M_B) / π ^ 2 + C₀)) / (n : ℝ) ^ 2 :=
      (hLip x hx a ha).trans ((mul_le_mul_of_nonneg_left hxa_le hL).trans_eq (by ring))
    rw [abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)]
    calc |_| / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)
        ≤ ((L * ((M_A + L + M_B) / π ^ 2 + C₀)) / (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 * π ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hs_ge
      _ = ((L * ((M_A + L + M_B) / π ^ 2 + C₀)) / π ^ 2) / (n : ℝ) ^ 4 := by ring
      _ ≤ ((L * ((M_A + L + M_B) / π ^ 2 + C₀)) / π ^ 2) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hn_pos 3)
            (pow_le_pow_right₀ hn1_r (by norm_num))
  have hsplit : x - (a + (A * a + ODE.sturmHalfInt q a + B) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) =
      (x - (a + (A * a + ODE.sturmHalfInt q x + B) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))) +
        (ODE.sturmHalfInt q x - ODE.sturmHalfInt q a) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hasymp hQ_diff).trans_eq (by ring))

end Helpers

/-! ### Section 3.2: Case (ii) (`h = ∞, H ∈ ℝ`) -/

section CaseTwo

/-- Congruence modulus `2 * ξ₁.den` synchronizing `(-1)^m` and `sin((m + 1/2) π ξ₁)` in
Case (ii). -/
def caseTwoPeriod (ξ₁ : ℚ) : ℕ :=
  2 * ξ₁.den

/-- Definitional unfolding of `caseTwoPeriod`. -/
theorem caseTwoPeriod_def (ξ₁ : ℚ) : caseTwoPeriod ξ₁ = 2 * ξ₁.den := by rfl

/-- Positivity of `caseTwoPeriod ξ₁`. -/
theorem caseTwoPeriod_pos (ξ₁ : ℚ) : 0 < caseTwoPeriod ξ₁ := by
  rw [caseTwoPeriod_def]; exact mul_pos (by norm_num) ξ₁.pos

private lemma two_le_caseTwoPeriod (ξ₁ : ℚ) : 2 ≤ caseTwoPeriod ξ₁ := by
  rw [caseTwoPeriod_def]
  have h1 : 1 ≤ ξ₁.den := ξ₁.pos
  omega

/-- Even-residue (`m ≡ 0 [MOD caseTwoPeriod ξ₁]`) limiting nodal shift function
`g(x) = (γ₁ sin(π ξ₁ / 2) - H - Q(1)) x + Q(x)`. -/
def caseTwoLimitFn (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) (x : ℝ) : ℝ :=
  (γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) * x + ODE.sturmHalfInt q x

/-- Definitional unfolding of `caseTwoLimitFn`. -/
theorem caseTwoLimitFn_def (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) :
    caseTwoLimitFn q H γ₁ ξ₁ = fun x ↦
      (γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) * x + ODE.sturmHalfInt q x := by
  rfl

/-- Pointwise evaluation formula for `caseTwoLimitFn`. -/
@[simp, grind =]
theorem caseTwoLimitFn_apply (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) (x : ℝ) :
    caseTwoLimitFn q H γ₁ ξ₁ x =
      (γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) * x + ODE.sturmHalfInt q x := by
  rfl

/-- Value of `caseTwoLimitFn` at `x = 0`. -/
theorem caseTwoLimitFn_zero (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) :
    caseTwoLimitFn q H γ₁ ξ₁ 0 = 0 := by
  rw [caseTwoLimitFn_apply, ODE.sturmHalfInt_zero]; ring

/-- Value of `caseTwoLimitFn` at `x = 1`: `g(1) = γ₁ sin(π ξ₁ / 2) - H`. -/
theorem caseTwoLimitFn_one (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) :
    caseTwoLimitFn q H γ₁ ξ₁ 1 = γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H := by
  rw [caseTwoLimitFn_apply]; ring

/-- Invariance of `caseTwoLimitFn` on `[0, 1]` under shifting `q` to `meanZeroPot q`. -/
theorem caseTwoLimitFn_eq_meanZeroPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (H γ₁ : ℝ) (ξ₁ : ℚ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    caseTwoLimitFn q H γ₁ ξ₁ x = caseTwoLimitFn (meanZeroPot q) H γ₁ ξ₁ x := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [caseTwoLimitFn_apply, caseTwoLimitFn_apply, sturmHalfInt_meanZeroPot hq h1,
    sturmHalfInt_meanZeroPot hq hx]
  ring

/-- Within-`[0, 1]` derivative of `caseTwoLimitFn q H γ₁ ξ₁`. -/
theorem hasDerivWithinAt_caseTwoLimitFn {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (H γ₁ : ℝ) (ξ₁ : ℚ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (caseTwoLimitFn q H γ₁ ξ₁)
      ((γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) + (1 / 2 : ℝ) * q x)
      (Icc 0 1) x := by
  rw [funext (caseTwoLimitFn_apply q H γ₁ ξ₁)]
  have hd_lin : HasDerivWithinAt
      (fun t : ℝ ↦ (γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) * t)
      (γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) (Icc 0 1) x :=
    ((hasDerivWithinAt_id x (Icc 0 1)).const_mul _).congr_deriv (mul_one _)
  exact hd_lin.add (hasDerivWithinAt_sturmHalfInt hq hx)

/-- Interior derivative of `caseTwoLimitFn q H γ₁ ξ₁` on `(0, 1)`. -/
theorem hasDerivAt_caseTwoLimitFn {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (H γ₁ : ℝ) (ξ₁ : ℚ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (caseTwoLimitFn q H γ₁ ξ₁)
      ((γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) + (1 / 2 : ℝ) * q x) x :=
  (hasDerivWithinAt_caseTwoLimitFn hq H γ₁ ξ₁ (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Derivative potential reconstruction formula in Case (ii) on `(0, 1)`:
`2 * (deriv g x - g 1) = meanZeroPot q x` for `g = caseTwoLimitFn q H γ₁ ξ₁`. -/
theorem caseTwoLimitFn_deriv_reconstruction {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (H γ₁ : ℝ) (ξ₁ : ℚ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (deriv (caseTwoLimitFn q H γ₁ ξ₁) x - caseTwoLimitFn q H γ₁ ξ₁ 1) = meanZeroPot q x := by
  rw [(hasDerivAt_caseTwoLimitFn hq H γ₁ ξ₁ hx).deriv, caseTwoLimitFn_one,
    ODE.sturmHalfInt_def, meanZeroPot_apply]
  ring

/-- Potential reconstruction formula in Case (ii) under `∫ t in 0..1, q t = 0`:
`2 * (deriv g x - g 1) = q x` on `(0, 1)`. -/
theorem caseTwoLimitFn_deriv_reconstruction_of_integral_zero {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq_int : ∫ t in (0 : ℝ)..1, q t = 0)
    (H γ₁ : ℝ) (ξ₁ : ℚ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (deriv (caseTwoLimitFn q H γ₁ ξ₁) x - caseTwoLimitFn q H γ₁ ξ₁ 1) = q x := by
  rw [caseTwoLimitFn_deriv_reconstruction hq H γ₁ ξ₁ hx, meanZeroPot_apply, hq_int, sub_zero]

/-- Odd-residue (`m ≡ 1 [MOD caseTwoPeriod ξ₁]`) limiting nodal shift function
`(-γ₁ sin(3 π ξ₁ / 2) - H - Q(1)) x + Q(x)`. -/
def caseTwoLimitFnOdd (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) (x : ℝ) : ℝ :=
  (-γ₁ * Real.sin (3 * π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) * x + ODE.sturmHalfInt q x

/-- Definitional unfolding of `caseTwoLimitFnOdd`. -/
theorem caseTwoLimitFnOdd_def (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) :
    caseTwoLimitFnOdd q H γ₁ ξ₁ = fun x ↦
      (-γ₁ * Real.sin (3 * π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) * x +
        ODE.sturmHalfInt q x := by
  rfl

/-- Pointwise evaluation formula for `caseTwoLimitFnOdd`. -/
@[simp, grind =]
theorem caseTwoLimitFnOdd_apply (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) (x : ℝ) :
    caseTwoLimitFnOdd q H γ₁ ξ₁ x =
      (-γ₁ * Real.sin (3 * π * (ξ₁ : ℝ) / 2) - H - ODE.sturmHalfInt q 1) * x +
        ODE.sturmHalfInt q x := by
  rfl

/-- Value of `caseTwoLimitFnOdd` at `x = 0`. -/
theorem caseTwoLimitFnOdd_zero (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) :
    caseTwoLimitFnOdd q H γ₁ ξ₁ 0 = 0 := by
  rw [caseTwoLimitFnOdd_apply, ODE.sturmHalfInt_zero]; ring

/-- Value of `caseTwoLimitFnOdd` at `x = 1`. -/
theorem caseTwoLimitFnOdd_one (q : ℝ → ℝ) (H γ₁ : ℝ) (ξ₁ : ℚ) :
    caseTwoLimitFnOdd q H γ₁ ξ₁ 1 = -γ₁ * Real.sin (3 * π * (ξ₁ : ℝ) / 2) - H := by
  rw [caseTwoLimitFnOdd_apply]; ring

private lemma tendsto_caseTwo_aux {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop)
    (hosc : ∀ k, (-1 : ℝ) ^ idx k * Real.sin (((idx k : ℝ) + 1 / 2) * π * (ξ₁ : ℝ)) = s)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k))
      atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1) / ((idx k : ℝ) + 1 / 2)))
      atTop (𝓝 ((γ₁ * s - H - ODE.sturmHalfInt q 1) * x + ODE.sturmHalfInt q x)) := by
  have hξ₁_icc : (ξ₁ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hξ₁.1.le, by exact_mod_cast hξ₁.2.le⟩
  obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseTwo hq H γ₀ γ₁ ξ₀ hξ₁_icc
  simpa only [add_zero] using tendsto_nodal_scaled_limit hq.continuousOn hC hx hidx
    (a := fun k ↦ ((j k : ℝ) + 1) / ((idx k : ℝ) + 1 / 2))
    (A := γ₁ * s - H - ODE.sturmHalfInt q 1) (B := 0)
    ((hidx.eventually (eventually_ge_atTop N₀)).mono fun k hk ↦
      Ioo_subset_Icc_self ((hL3 (idx k) hk).1.2.1 (j k)))
    (Eventually.of_forall fun k ↦ by
      have hj : (j k : ℝ) + 1 ≤ idx k := by exact_mod_cast (j k).isLt
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith)
    hx_lim
    ((hidx.eventually (eventually_ge_atTop (max 1 N₀))).mono fun k hk ↦ by
      refine ⟨(le_max_left 1 _).trans hk, (le_of_eq ?_).trans
        ((hL3 (idx k) ((le_max_right 1 _).trans hk)).2 (j k))⟩
      have hosc' : (-1 : ℝ) ^ idx k * γ₁ *
          Real.sin (((idx k : ℝ) + 1 / 2) * π * (ξ₁ : ℝ)) = γ₁ * s := by
        linear_combination γ₁ * hosc k
      congr 1; rw [hosc']; ring)

/-- **Case (ii) nodal limit along `m ≡ 0 [MOD caseTwoPeriod ξ₁]`**:
`(m + 1/2)^2 π^2 (x_m^j - (j + 1) / (m + 1/2)) → caseTwoLimitFn q H γ₁ ξ₁ x`. -/
theorem tendsto_caseTwo_even {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop) (hmod : ∀ k, idx k % caseTwoPeriod ξ₁ = 0)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k))
      atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1) / ((idx k : ℝ) + 1 / 2)))
      atTop (𝓝 (caseTwoLimitFn q H γ₁ ξ₁ x)) := by
  rw [caseTwoLimitFn_apply]
  refine tendsto_caseTwo_aux hq H γ₀ γ₁ ξ₀ hξ₁ hx j hidx (fun k ↦ ?_) hx_lim
  obtain ⟨hp, z, hph⟩ := neg_one_pow_and_phase_even (by simpa [caseTwoPeriod_def] using hmod k)
  rw [hp, one_mul, hph]; exact Real.sin_periodic.int_mul z _

/-- **Case (ii) nodal limit along `m ≡ 1 [MOD caseTwoPeriod ξ₁]`**:
`(m + 1/2)^2 π^2 (x_m^j - (j + 1) / (m + 1/2)) → caseTwoLimitFnOdd q H γ₁ ξ₁ x`. -/
theorem tendsto_caseTwo_odd {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop) (hmod : ∀ k, idx k % caseTwoPeriod ξ₁ = 1)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k))
      atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1) / ((idx k : ℝ) + 1 / 2)))
      atTop (𝓝 (caseTwoLimitFnOdd q H γ₁ ξ₁ x)) := by
  rw [caseTwoLimitFnOdd_apply, show -γ₁ * Real.sin (3 * π * (ξ₁ : ℝ) / 2) =
    γ₁ * (-Real.sin (3 * π * (ξ₁ : ℝ) / 2)) by ring]
  refine tendsto_caseTwo_aux hq H γ₀ γ₁ ξ₀ hξ₁ hx j hidx (fun k ↦ ?_) hx_lim
  obtain ⟨hp, z, hph⟩ := neg_one_pow_and_phase_odd (by simpa [caseTwoPeriod_def] using hmod k)
  rw [hp, neg_one_mul, hph, Real.sin_periodic.int_mul z _]

/-- Density along `m ≡ 0 [MOD caseTwoPeriod ξ₁]` uniquely determines `caseTwoLimitFn` on
`[0, 1]`. -/
theorem caseTwoLimitFn_eq_of_dense {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {H H' γ₀ γ₁ γ₀' γ₁' ξ₀ ξ₀' : ℝ} {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 0)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) n j =
        nodalZeroSeq q' ⊤ (H' : WithTop ℝ) γ₀' γ₁' ξ₀' (ξ₁ : ℝ) n j) :
    ∀ x ∈ Icc (0 : ℝ) 1, caseTwoLimitFn q H γ₁ ξ₁ x = caseTwoLimitFn q' H' γ₁' ξ₁ x := by
  intro x hx
  obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
    exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd0 hx
  have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
  have hmod' : ∀ k, idx k % caseTwoPeriod ξ₁ = 0 := fun k ↦ by simpa using hmod k
  have hL := tendsto_caseTwo_even hq H γ₀ γ₁ ξ₀ hξ₁ hx j hidx hmod' hlim
  have hev_eq : ∀ᶠ k in atTop,
      nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k) =
        nodalZeroSeq q' ⊤ (H' : WithTop ℝ) γ₀' γ₁' ξ₀' (ξ₁ : ℝ) (idx k) (j k) :=
    (hidx.eventually heq).mono fun k hk ↦ hk (j k) (hjS k)
  have hR := tendsto_caseTwo_even hq' H' γ₀' γ₁' ξ₀' hξ₁ hx j hidx hmod' (hlim.congr' hev_eq)
  exact tendsto_nhds_unique hL (hR.congr' (hev_eq.mono fun k hk ↦ by dsimp only; rw [← hk]))

/-- Density along `m ≡ 1 [MOD caseTwoPeriod ξ₁]` uniquely determines `caseTwoLimitFnOdd` on
`[0, 1]`. -/
theorem caseTwoLimitFnOdd_eq_of_dense {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {H H' γ₀ γ₁ γ₀' γ₁' ξ₀ ξ₀' : ℝ} {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd1 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) n j =
        nodalZeroSeq q' ⊤ (H' : WithTop ℝ) γ₀' γ₁' ξ₀' (ξ₁ : ℝ) n j) :
    ∀ x ∈ Icc (0 : ℝ) 1, caseTwoLimitFnOdd q H γ₁ ξ₁ x = caseTwoLimitFnOdd q' H' γ₁' ξ₁ x := by
  intro x hx
  obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
    exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd1 hx
  have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
  have hmod' : ∀ k, idx k % caseTwoPeriod ξ₁ = 1 := fun k ↦ by
    rw [hmod k]; exact Nat.mod_eq_of_lt (two_le_caseTwoPeriod ξ₁)
  have hL := tendsto_caseTwo_odd hq H γ₀ γ₁ ξ₀ hξ₁ hx j hidx hmod' hlim
  have hev_eq : ∀ᶠ k in atTop,
      nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k) =
        nodalZeroSeq q' ⊤ (H' : WithTop ℝ) γ₀' γ₁' ξ₀' (ξ₁ : ℝ) (idx k) (j k) :=
    (hidx.eventually heq).mono fun k hk ↦ hk (j k) (hjS k)
  have hR := tendsto_caseTwo_odd hq' H' γ₀' γ₁' ξ₀' hξ₁ hx j hidx hmod' (hlim.congr' hev_eq)
  exact tendsto_nhds_unique hL (hR.congr' (hev_eq.mono fun k hk ↦ by dsimp only; rw [← hk]))

/-- **Theorem 2 (Case (ii) Uniqueness up to mean-zero shift)**: for `q, q' ∈ C¹([0, 1])` and
`ξ₁ ∈ (0, 1) ∩ ℚ`, dense common nodal zeros along `m ≡ 0` and `m ≡ 1` modulo `caseTwoPeriod ξ₁`
imply `meanZeroPot q = meanZeroPot q'` on `[0, 1]`, `H = H'`, and `γ₁ = γ₁'`. -/
theorem theorem2_shift {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {H H' γ₀ γ₁ γ₀' γ₁' ξ₀ ξ₀' : ℝ} {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 0)
    (hd1 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) n j =
        nodalZeroSeq q' ⊤ (H' : WithTop ℝ) γ₀' γ₁' ξ₀' (ξ₁ : ℝ) n j) :
    (∀ x ∈ Icc (0 : ℝ) 1, meanZeroPot q x = meanZeroPot q' x) ∧ H = H' ∧ γ₁ = γ₁' := by
  have hg0 := caseTwoLimitFn_eq_of_dense hq hq' hξ₁ hd0 heq
  have hg1 := caseTwoLimitFnOdd_eq_of_dense hq hq' hξ₁ hd1 heq
  have hev1 : γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H =
      γ₁' * Real.sin (π * (ξ₁ : ℝ) / 2) - H' := by
    simpa only [caseTwoLimitFn_one] using hg0 1 ⟨zero_le_one, le_rfl⟩
  have hodd1 : -γ₁ * Real.sin (3 * π * (ξ₁ : ℝ) / 2) - H =
      -γ₁' * Real.sin (3 * π * (ξ₁ : ℝ) / 2) - H' := by
    simpa only [caseTwoLimitFnOdd_one] using hg1 1 ⟨zero_le_one, le_rfl⟩
  have hQ_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      ODE.sturmHalfInt (meanZeroPot q) x = ODE.sturmHalfInt (meanZeroPot q') x := fun x hx ↦ by
    have hgx := hg0 x hx
    rw [caseTwoLimitFn_eq_meanZeroPot hq.continuousOn H γ₁ ξ₁ hx,
      caseTwoLimitFn_eq_meanZeroPot hq'.continuousOn H' γ₁' ξ₁ hx,
      caseTwoLimitFn_apply, caseTwoLimitFn_apply, ODE.sturmHalfInt_def (meanZeroPot q) 1,
      integral_meanZeroPot hq.continuousOn, ODE.sturmHalfInt_def (meanZeroPot q') 1,
      integral_meanZeroPot hq'.continuousOn, mul_zero] at hgx
    linear_combination hgx - hev1 * x
  have hq_shift := meanZeroPot_eqOn_of_sturmHalfInt_eq hq.continuousOn hq'.continuousOn hQ_eq
  have hγ₁ : γ₁ = γ₁' := by
    rcases mul_eq_zero.1 (show (γ₁ - γ₁') *
        (Real.sin (π * (ξ₁ : ℝ) / 2) + Real.sin (3 * π * (ξ₁ : ℝ) / 2)) = 0 by linarith) with h | h
    · linarith
    · exact absurd h (sin_half_add_sin_three_half_pos hξ₁).ne'
  exact ⟨hq_shift, by subst hγ₁; linarith, hγ₁⟩

/-- **Theorem 2 (Case (ii) Uniqueness)**: under `∫ t in 0..1, q t = 0` and `∫ t in 0..1, q' t = 0`,
dense common nodal zeros along `m ≡ 0` and `m ≡ 1` modulo `caseTwoPeriod ξ₁` uniquely determine
`q` on `[0, 1]`, `H`, and `γ₁`. -/
theorem theorem2 {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    (hq_int : ∫ t in (0 : ℝ)..1, q t = 0) (hq'_int : ∫ t in (0 : ℝ)..1, q' t = 0)
    {H H' γ₀ γ₁ γ₀' γ₁' ξ₀ ξ₀' : ℝ} {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 0)
    (hd1 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) n j =
        nodalZeroSeq q' ⊤ (H' : WithTop ℝ) γ₀' γ₁' ξ₀' (ξ₁ : ℝ) n j) :
    (∀ x ∈ Icc (0 : ℝ) 1, q x = q' x) ∧ H = H' ∧ γ₁ = γ₁' := by
  obtain ⟨hq_shift, hH, hγ₁⟩ := theorem2_shift hq hq' hξ₁ hd0 hd1 heq
  refine ⟨fun x hx ↦ ?_, hH, hγ₁⟩
  simpa only [meanZeroPot_apply, hq_int, hq'_int, sub_zero] using hq_shift x hx

/-- **Theorem 2 Reconstruction**: if `g : ℝ → ℝ` agrees on `[0, 1]` with the Case (ii) nodal limit
along `m ≡ 0 [MOD caseTwoPeriod ξ₁]` (with `ξ₀ ∈ [0, 1]` or any dense subset `S`), then `g`
reconstructs `meanZeroPot q` on `(0, 1)` and `γ₁ sin(π ξ₁ / 2) - H = g 1`. -/
theorem theorem2_reconstruction {q g : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    {H γ₀ γ₁ ξ₀ : ℝ} {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 0)
    (hg_lim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ (idx : ℕ → ℕ) (j : ∀ k, Fin (idx k)),
      Tendsto idx atTop atTop → (∀ k, idx k % caseTwoPeriod ξ₁ = 0) →
      (∀ k, j k ∈ S (idx k)) →
      Tendsto (fun k ↦ nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k))
        atTop (𝓝 x) →
      Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1) / ((idx k : ℝ) + 1 / 2))) atTop (𝓝 (g x))) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv g x - g 1) = meanZeroPot q x) ∧
      γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H = g 1 ∧
      γ₁ = (g 1 + H) / Real.sin (π * (ξ₁ : ℝ) / 2) ∧
      H = γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - g 1 := by
  have hg_eq : ∀ x ∈ Icc (0 : ℝ) 1, g x = caseTwoLimitFn q H γ₁ ξ₁ x := fun x hx ↦ by
    obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
      exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd0 hx
    have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
    have hmod' : ∀ k, idx k % caseTwoPeriod ξ₁ = 0 := fun k ↦ by simpa using hmod k
    exact tendsto_nhds_unique (hg_lim x hx idx j hidx hmod' hjS hlim)
      (tendsto_caseTwo_even hq H γ₀ γ₁ ξ₀ hξ₁ hx j hidx hmod' hlim)
  have hg1 : g 1 = γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H :=
    (hg_eq 1 ⟨zero_le_one, le_rfl⟩).trans (caseTwoLimitFn_one q H γ₁ ξ₁)
  refine ⟨fun x hx ↦ ?_, hg1.symm, ?_, by linarith⟩
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2)
      fun y hy ↦ hg_eq y hy), hg1, ← caseTwoLimitFn_one q H γ₁ ξ₁]
    exact caseTwoLimitFn_deriv_reconstruction hq.continuousOn H γ₁ ξ₁ hx
  · rw [eq_div_iff (sin_half_pi_rat_pos hξ₁).ne']; linarith

/-- Theorem 2 potential reconstruction under `∫ t in 0..1, q t = 0`:
`2 * (deriv g x - g 1) = q x` on `(0, 1)`. -/
theorem theorem2_reconstruction_of_integral_zero {q g : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq_int : ∫ t in (0 : ℝ)..1, q t = 0)
    {H γ₀ γ₁ ξ₀ : ℝ} {ξ₁ : ℚ} (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (caseTwoPeriod ξ₁) 0)
    (hg_lim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ (idx : ℕ → ℕ) (j : ∀ k, Fin (idx k)),
      Tendsto idx atTop atTop → (∀ k, idx k % caseTwoPeriod ξ₁ = 0) →
      (∀ k, j k ∈ S (idx k)) →
      Tendsto (fun k ↦ nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k))
        atTop (𝓝 x) →
      Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1) / ((idx k : ℝ) + 1 / 2))) atTop (𝓝 (g x))) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv g x - g 1) = q x) ∧
      γ₁ * Real.sin (π * (ξ₁ : ℝ) / 2) - H = g 1 := by
  obtain ⟨hrec, hg1, _⟩ := theorem2_reconstruction hq hξ₁ hd0 hg_lim
  exact ⟨fun x hx ↦ by simpa only [meanZeroPot_apply, hq_int, sub_zero] using hrec x hx, hg1⟩

/-- Smooth mean-zero potential `x ↦ cos(π x) + x - 1/2` from Example 2 (`arXiv:2202.03336`). -/
def ex2Pot (x : ℝ) : ℝ :=
  Real.cos (π * x) + x - 1 / 2

/-- Definitional unfolding of `ex2Pot`. -/
theorem ex2Pot_def : ex2Pot = fun x ↦ Real.cos (π * x) + x - 1 / 2 := by rfl

/-- Pointwise evaluation formula for `ex2Pot`. -/
@[simp, grind =]
theorem ex2Pot_apply (x : ℝ) : ex2Pot x = Real.cos (π * x) + x - 1 / 2 := by rfl

private lemma continuous_ex2Pot : Continuous ex2Pot := by
  rw [ex2Pot_def]
  exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add continuous_id).sub
    continuous_const

/-- `ex2Pot` is `C¹` on `[0, 1]`. -/
theorem contDiffOn_ex2Pot : ContDiffOn ℝ 1 ex2Pot (Icc 0 1) := by
  rw [ex2Pot_def]
  exact (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add contDiff_id).sub
    contDiff_const).contDiffOn

private lemma integral_ex2Pot_eq (x : ℝ) :
    ∫ t in (0 : ℝ)..x, ex2Pot t = Real.sin (π * x) / π + x ^ 2 / 2 - x / 2 := by
  let F : ℝ → ℝ := fun t ↦ Real.sin (π * t) / π + t ^ 2 / 2 - t / 2
  have hF : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt F (ex2Pot t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (π * s) / π) (Real.cos (π * t)) t :=
      (((Real.hasDerivAt_sin (π * t)).comp t
        ((hasDerivAt_id t).const_mul π)).div_const π).congr_deriv (by field_simp [Real.pi_ne_zero])
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t :=
      ((hasDerivAt_id t).div_const 2).congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (ex2Pot_apply t).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (continuous_ex2Pot.intervalIntegrable 0 x)]
  dsimp only [F]; rw [mul_zero, Real.sin_zero]; ring

private lemma sturmHalfInt_ex2Pot (x : ℝ) :
    ODE.sturmHalfInt ex2Pot x = Real.sin (π * x) / (2 * π) + (x / 2) * (x / 2 - 1 / 2) := by
  rw [ODE.sturmHalfInt_def, integral_ex2Pot_eq]; field_simp [Real.pi_ne_zero]; ring

/-- `ex2Pot` has zero mean on `[0, 1]`: `∫ t in 0..1, ex2Pot t = 0`. -/
theorem integral_ex2Pot : ∫ t in (0 : ℝ)..1, ex2Pot t = 0 := by
  rw [integral_ex2Pot_eq, mul_one, Real.sin_pi]; ring

/-- Example 2 period: `caseTwoPeriod (2 / 5) = 10`. -/
theorem ex2_period : caseTwoPeriod (2 / 5 : ℚ) = 10 := by
  rw [caseTwoPeriod_def]; norm_num

/-- Closed-form evaluation of `caseTwoLimitFn ex2Pot 2 3 (2 / 5)`. -/
theorem ex2_limitFn (x : ℝ) :
    caseTwoLimitFn ex2Pot 2 3 (2 / 5 : ℚ) x =
      (3 * Real.sin (π / 5) - 2) * x + Real.sin (π * x) / (2 * π) +
        (x / 2) * (x / 2 - 1 / 2) := by
  rw [caseTwoLimitFn_apply, sturmHalfInt_ex2Pot 1, sturmHalfInt_ex2Pot x, mul_one, Real.sin_pi,
    show π * ((2 / 5 : ℚ) : ℝ) / 2 = π / 5 by push_cast; ring]
  field_simp [Real.pi_ne_zero]; ring

/-- **Example 2 nodal asymptotic expansion (`main.tex:811–816`)**: the interior nodal zeros of
`(ex2Pot, h = ∞, H = 2, γ₁ = 3, ξ₁ = 2 / 5)` satisfy the displayed expansion up to `O(n⁻³)`. -/
theorem ex2_nodal_asymp (γ₀ ξ₀ : ℝ) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀, ∀ j : Fin n,
      let x := nodalZeroSeq ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ) γ₀ 3 ξ₀ ((2 / 5 : ℚ) : ℝ) n j
      let a := ((j : ℝ) + 1) / ((n : ℝ) + 1 / 2)
      |x - (a - ((2 - (-1 : ℝ) ^ n * 3 * Real.sin ((2 * (n : ℝ) + 1) / 5 * π)) /
            (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * a +
          (1 / (2 * ((n : ℝ) + 1 / 2) ^ 2 * π ^ 3)) *
            (Real.sin (((j : ℝ) + 1) * π / ((n : ℝ) + 1 / 2)) +
              (((j : ℝ) + 1) * π / ((n : ℝ) + 1 / 2)) *
                (((j : ℝ) + 1) / (2 * (n : ℝ) + 1) - 1 / 2)))| ≤ C / (n : ℝ) ^ 3 := by
  have hξ₁ : ((2 / 5 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨N₀, C₀, hC₀, hL3⟩ := lemma3_caseTwo contDiffOn_ex2Pot 2 γ₀ 3 ξ₀ hξ₁
  obtain ⟨L, hL, hLip⟩ := exists_sturmHalfInt_lipschitz contDiffOn_ex2Pot.continuousOn
  have hQ1 : ODE.sturmHalfInt ex2Pot 1 = 0 := by
    rw [ODE.sturmHalfInt_def, integral_ex2Pot, mul_zero]
  refine ⟨max 1 N₀, C₀ + (L * ((5 + L + 0) / π ^ 2 + C₀)) / π ^ 2, by positivity, fun n hn j ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  obtain ⟨hnod, hjs⟩ := hL3 n ((le_max_right 1 _).trans hn)
  have hj := hjs j
  set x := nodalZeroSeq ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ) γ₀ 3 ξ₀ ((2 / 5 : ℚ) : ℝ) n j
  set a := ((j : ℝ) + 1) / ((n : ℝ) + 1 / 2)
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hnod.2.1 j)
  have ha_icc : a ∈ Icc (0 : ℝ) 1 := by
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  let A_n : ℝ := -(2 - (-1 : ℝ) ^ n * 3 * Real.sin ((2 * (n : ℝ) + 1) / 5 * π))
  have hA_bd : |A_n| ≤ 5 := by
    dsimp only [A_n]; rw [abs_neg]
    have hs : |(-1 : ℝ) ^ n * 3 * Real.sin ((2 * (n : ℝ) + 1) / 5 * π)| ≤ 3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)
  have hph_id : ((n : ℝ) + 1 / 2) * π * ((2 / 5 : ℚ) : ℝ) = (2 * (n : ℝ) + 1) / 5 * π := by
    push_cast; ring
  have hasymp : |x - (a + (A_n * a + ODE.sturmHalfInt ex2Pot x + 0) /
      (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))| ≤ C₀ / (n : ℝ) ^ 3 :=
    (le_of_eq (by congr 1; dsimp only [A_n]; rw [hQ1, hph_id]; ring)).trans hj
  have hrep := nodal_halfInt_grid_replace hL hLip hn1 hC₀ hx_icc ha_icc hA_bd
    (by norm_num : |(0 : ℝ)| ≤ 0) hasymp
  have hQa_id : ODE.sturmHalfInt ex2Pot a / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) =
      (1 / (2 * ((n : ℝ) + 1 / 2) ^ 2 * π ^ 3)) *
        (Real.sin (((j : ℝ) + 1) * π / ((n : ℝ) + 1 / 2)) +
          (((j : ℝ) + 1) * π / ((n : ℝ) + 1 / 2)) *
            (((j : ℝ) + 1) / (2 * (n : ℝ) + 1) - 1 / 2)) := by
    rw [sturmHalfInt_ex2Pot a]
    have hd1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hd2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show π * a = ((j : ℝ) + 1) * π / ((n : ℝ) + 1 / 2) by dsimp only [a]; field_simp [hd1],
      show a / 2 = ((j : ℝ) + 1) / (2 * (n : ℝ) + 1) by dsimp only [a]; field_simp [hd1, hd2]]
    field_simp [Real.pi_ne_zero, hd1, hd2]
  dsimp only
  refine (le_of_eq ?_).trans hrep
  congr 1; rw [← hQa_id]; dsimp only [A_n]
  have hd : ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2 ≠ 0 := by positivity
  field_simp [hd]; ring

/-- **Example 2 (`arXiv:2202.03336` Section 3.2)**: closed-form evaluation of `g`, potential
reconstruction `2 * (deriv g x - g 1) = ex2Pot x`, recovery `(g 1 + 2) / sin(π / 5) = 3`, and
nodal shift convergence along `m = 10 * (k + 1)`. -/
theorem example2 (γ₀ ξ₀ : ℝ) :
    let g := caseTwoLimitFn ex2Pot 2 3 (2 / 5 : ℚ)
    (∀ x : ℝ, g x = (3 * Real.sin (π / 5) - 2) * x + Real.sin (π * x) / (2 * π) +
        (x / 2) * (x / 2 - 1 / 2)) ∧
      g 1 = 3 * Real.sin (π / 5) - 2 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv g x - g 1) = ex2Pot x) ∧
      (g 1 + 2) / Real.sin (π / 5) = 3 ∧
      ∀ {x : ℝ} {j : ∀ k : ℕ, Fin (10 * (k + 1))},
        x ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun k ↦ nodalZeroSeq ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ) γ₀ 3 ξ₀ ((2 / 5 : ℚ) : ℝ)
          (10 * (k + 1)) (j k)) atTop (𝓝 x) →
        Tendsto (fun k ↦ (((10 * (k + 1) : ℕ) : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
          (nodalZeroSeq ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ) γ₀ 3 ξ₀ ((2 / 5 : ℚ) : ℝ)
            (10 * (k + 1)) (j k) -
            ((j k : ℝ) + 1) / (((10 * (k + 1) : ℕ) : ℝ) + 1 / 2))) atTop (𝓝 (g x)) := by
  dsimp only
  have hξ₁ : (2 / 5 : ℚ) ∈ Ioo (0 : ℚ) 1 := by norm_num
  have hsin_ne : Real.sin (π / 5) ≠ 0 := by
    have hp := sin_half_pi_rat_pos hξ₁
    rw [show π * ((2 / 5 : ℚ) : ℝ) / 2 = π / 5 by push_cast; ring] at hp
    exact hp.ne'
  refine ⟨ex2_limitFn, ?_, ?_, ?_, fun {x j} hx hlim ↦ ?_⟩
  · rw [caseTwoLimitFn_one, show π * ((2 / 5 : ℚ) : ℝ) / 2 = π / 5 by push_cast; ring]
  · intro x hx
    exact caseTwoLimitFn_deriv_reconstruction_of_integral_zero contDiffOn_ex2Pot.continuousOn
      integral_ex2Pot 2 3 (2 / 5 : ℚ) hx
  · rw [caseTwoLimitFn_one, show π * ((2 / 5 : ℚ) : ℝ) / 2 = π / 5 by push_cast; ring]
    field_simp [hsin_ne]; ring
  · have hidx : Tendsto (fun k : ℕ ↦ 10 * (k + 1)) atTop atTop :=
      (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
    have hmod : ∀ k : ℕ, (10 * (k + 1)) % caseTwoPeriod (2 / 5 : ℚ) = 0 := fun k ↦ by
      rw [ex2_period]; omega
    exact tendsto_caseTwo_even contDiffOn_ex2Pot 2 γ₀ 3 ξ₀ hξ₁ hx j hidx hmod hlim

/-- **Joint intended-domain non-vacuity for Theorem 2**: all hypotheses of `theorem2` hold jointly
on `ex2Pot x = cos(π x) + x - 1/2` with `H = 2, γ₁ = 3, ξ₁ = 2 / 5` and `S _ = univ` modulo `10`. -/
theorem example2_theorem2_nonvacuous :
    ContDiffOn ℝ 1 ex2Pot (Icc 0 1) ∧
      (∫ t in (0 : ℝ)..1, ex2Pot t = 0) ∧
      (2 / 5 : ℚ) ∈ Ioo (0 : ℚ) 1 ∧
      IsDenseNodalMod (fun _ ↦ univ) ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ) 1 3 (1 / 2)
        ((2 / 5 : ℚ) : ℝ) 10 0 ∧
      IsDenseNodalMod (fun _ ↦ univ) ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ) 1 3 (1 / 2)
        ((2 / 5 : ℚ) : ℝ) 10 1 := by
  have hξ₀_icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hξ₁_icc : ((2 / 5 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨contDiffOn_ex2Pot, integral_ex2Pot, by norm_num, ?_, ?_⟩
  · exact isDenseNodalMod_univ contDiffOn_ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ)
      (Or.inr WithTop.coe_ne_top) 1 3 hξ₀_icc hξ₁_icc (by norm_num : 0 < 10) 0
  · exact isDenseNodalMod_univ contDiffOn_ex2Pot ⊤ ((2 : ℝ) : WithTop ℝ)
      (Or.inr WithTop.coe_ne_top) 1 3 hξ₀_icc hξ₁_icc (by norm_num : 0 < 10) 1

end CaseTwo

/-! ### Section 3.3: Case (iii) (`h ∈ ℝ, H = ∞`) -/

section CaseThree

/-- Congruence modulus `2 * ξ₀.den` synchronizing `cos((m + 1/2) π ξ₀)` in Case (iii). -/
def caseThreePeriod (ξ₀ : ℚ) : ℕ :=
  2 * ξ₀.den

/-- Definitional unfolding of `caseThreePeriod`. -/
theorem caseThreePeriod_def (ξ₀ : ℚ) : caseThreePeriod ξ₀ = 2 * ξ₀.den := by rfl

/-- Positivity of `caseThreePeriod ξ₀`. -/
theorem caseThreePeriod_pos (ξ₀ : ℚ) : 0 < caseThreePeriod ξ₀ := by
  rw [caseThreePeriod_def]; exact mul_pos (by norm_num) ξ₀.pos

private lemma two_le_caseThreePeriod (ξ₀ : ℚ) : 2 ≤ caseThreePeriod ξ₀ := by
  rw [caseThreePeriod_def]
  have h0 : 1 ≤ ξ₀.den := ξ₀.pos
  omega

/-- Even-residue (`m ≡ 0 [MOD caseThreePeriod ξ₀]`) limiting nodal shift function
`ψ(x) = (h - Q(1) - γ₀ cos(π ξ₀ / 2)) x + Q(x) - h + γ₀ cos(π ξ₀ / 2)`. -/
def caseThreeLimitFn (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) (x : ℝ) : ℝ :=
  (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)) * x + ODE.sturmHalfInt q x - h +
    γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)

/-- Definitional unfolding of `caseThreeLimitFn`. -/
theorem caseThreeLimitFn_def (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) :
    caseThreeLimitFn q h γ₀ ξ₀ = fun x ↦
      (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)) * x +
        ODE.sturmHalfInt q x - h + γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) := by
  rfl

/-- Pointwise evaluation formula for `caseThreeLimitFn`. -/
@[simp, grind =]
theorem caseThreeLimitFn_apply (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) (x : ℝ) :
    caseThreeLimitFn q h γ₀ ξ₀ x =
      (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)) * x +
        ODE.sturmHalfInt q x - h + γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) := by
  rfl

/-- Value of `caseThreeLimitFn` at `x = 0`: `ψ(0) = γ₀ cos(π ξ₀ / 2) - h`. -/
theorem caseThreeLimitFn_zero (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) :
    caseThreeLimitFn q h γ₀ ξ₀ 0 = γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) - h := by
  rw [caseThreeLimitFn_apply, ODE.sturmHalfInt_zero]; ring

/-- Value of `caseThreeLimitFn` at `x = 1`. -/
theorem caseThreeLimitFn_one (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) :
    caseThreeLimitFn q h γ₀ ξ₀ 1 = 0 := by
  rw [caseThreeLimitFn_apply]; ring

/-- Invariance of `caseThreeLimitFn` on `[0, 1]` under shifting `q` to `meanZeroPot q`. -/
theorem caseThreeLimitFn_eq_meanZeroPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h γ₀ : ℝ) (ξ₀ : ℚ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    caseThreeLimitFn q h γ₀ ξ₀ x = caseThreeLimitFn (meanZeroPot q) h γ₀ ξ₀ x := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [caseThreeLimitFn_apply, caseThreeLimitFn_apply, sturmHalfInt_meanZeroPot hq h1,
    sturmHalfInt_meanZeroPot hq hx]
  ring

/-- Within-`[0, 1]` derivative of `caseThreeLimitFn q h γ₀ ξ₀`. -/
theorem hasDerivWithinAt_caseThreeLimitFn {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h γ₀ : ℝ) (ξ₀ : ℚ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (caseThreeLimitFn q h γ₀ ξ₀)
      ((h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)) + (1 / 2 : ℝ) * q x)
      (Icc 0 1) x := by
  rw [funext (caseThreeLimitFn_apply q h γ₀ ξ₀)]
  have hd_lin : HasDerivWithinAt
      (fun t : ℝ ↦ (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)) * t)
      (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)) (Icc 0 1) x :=
    ((hasDerivWithinAt_id x (Icc 0 1)).const_mul _).congr_deriv (mul_one _)
  exact (((hd_lin.add (hasDerivWithinAt_sturmHalfInt hq hx)).sub_const h).add_const _)

/-- Interior derivative of `caseThreeLimitFn q h γ₀ ξ₀` on `(0, 1)`. -/
theorem hasDerivAt_caseThreeLimitFn {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h γ₀ : ℝ) (ξ₀ : ℚ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (caseThreeLimitFn q h γ₀ ξ₀)
      ((h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2)) + (1 / 2 : ℝ) * q x) x :=
  (hasDerivWithinAt_caseThreeLimitFn hq h γ₀ ξ₀ (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Derivative potential reconstruction formula in Case (iii) on `(0, 1)`:
`2 * (deriv ψ x + ψ 0) = meanZeroPot q x` for `ψ = caseThreeLimitFn q h γ₀ ξ₀`. -/
theorem caseThreeLimitFn_deriv_reconstruction {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h γ₀ : ℝ) (ξ₀ : ℚ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (deriv (caseThreeLimitFn q h γ₀ ξ₀) x + caseThreeLimitFn q h γ₀ ξ₀ 0) =
      meanZeroPot q x := by
  rw [(hasDerivAt_caseThreeLimitFn hq h γ₀ ξ₀ hx).deriv, caseThreeLimitFn_zero,
    ODE.sturmHalfInt_def, meanZeroPot_apply]
  ring

/-- Potential reconstruction formula in Case (iii) under `∫ t in 0..1, q t = 0`:
`2 * (deriv ψ x + ψ 0) = q x` on `(0, 1)`. -/
theorem caseThreeLimitFn_deriv_reconstruction_of_integral_zero {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq_int : ∫ t in (0 : ℝ)..1, q t = 0)
    (h γ₀ : ℝ) (ξ₀ : ℚ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (deriv (caseThreeLimitFn q h γ₀ ξ₀) x + caseThreeLimitFn q h γ₀ ξ₀ 0) = q x := by
  rw [caseThreeLimitFn_deriv_reconstruction hq h γ₀ ξ₀ hx, meanZeroPot_apply, hq_int, sub_zero]

/-- Odd-residue (`m ≡ 1 [MOD caseThreePeriod ξ₀]`) limiting nodal shift function
`(h - Q(1) - γ₀ cos(3 π ξ₀ / 2)) x + Q(x) - h + γ₀ cos(3 π ξ₀ / 2)`. -/
def caseThreeLimitFnOdd (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) (x : ℝ) : ℝ :=
  (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2)) * x + ODE.sturmHalfInt q x -
    h + γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2)

/-- Definitional unfolding of `caseThreeLimitFnOdd`. -/
theorem caseThreeLimitFnOdd_def (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) :
    caseThreeLimitFnOdd q h γ₀ ξ₀ = fun x ↦
      (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2)) * x +
        ODE.sturmHalfInt q x - h + γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2) := by
  rfl

/-- Pointwise evaluation formula for `caseThreeLimitFnOdd`. -/
@[simp, grind =]
theorem caseThreeLimitFnOdd_apply (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) (x : ℝ) :
    caseThreeLimitFnOdd q h γ₀ ξ₀ x =
      (h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2)) * x +
        ODE.sturmHalfInt q x - h + γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2) := by
  rfl

/-- Value of `caseThreeLimitFnOdd` at `x = 0`. -/
theorem caseThreeLimitFnOdd_zero (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) :
    caseThreeLimitFnOdd q h γ₀ ξ₀ 0 = γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2) - h := by
  rw [caseThreeLimitFnOdd_apply, ODE.sturmHalfInt_zero]; ring

/-- Value of `caseThreeLimitFnOdd` at `x = 1`. -/
theorem caseThreeLimitFnOdd_one (q : ℝ → ℝ) (h γ₀ : ℝ) (ξ₀ : ℚ) :
    caseThreeLimitFnOdd q h γ₀ ξ₀ 1 = 0 := by
  rw [caseThreeLimitFnOdd_apply]; ring

private lemma tendsto_caseThree_aux {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (ξ₁ : ℝ)
    {x c : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop)
    (hosc : ∀ k, Real.cos (((idx k : ℝ) + 1 / 2) * π * (ξ₀ : ℝ)) = c)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k))
      atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / ((idx k : ℝ) + 1 / 2)))
      atTop (𝓝 ((h - ODE.sturmHalfInt q 1 - γ₀ * c) * x + ODE.sturmHalfInt q x - h + γ₀ * c)) := by
  have hξ₀_icc : (ξ₀ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hξ₀.1.le, by exact_mod_cast hξ₀.2.le⟩
  obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseThree hq h γ₀ γ₁ hξ₀_icc ξ₁
  have hlim := tendsto_nodal_scaled_limit hq.continuousOn hC hx hidx
    (a := fun k ↦ ((j k : ℝ) + 1 / 2) / ((idx k : ℝ) + 1 / 2))
    (A := h - ODE.sturmHalfInt q 1 - γ₀ * c) (B := -h + γ₀ * c)
    ((hidx.eventually (eventually_ge_atTop N₀)).mono fun k hk ↦
      Ioo_subset_Icc_self ((hL3 (idx k) hk).1.2.1 (j k)))
    (Eventually.of_forall fun k ↦ by
      have hj : (j k : ℝ) + 1 ≤ idx k := by exact_mod_cast (j k).isLt
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith)
    hx_lim
    ((hidx.eventually (eventually_ge_atTop (max 1 N₀))).mono fun k hk ↦
      ⟨(le_max_left 1 _).trans hk, (le_of_eq (by
        congr 1; rw [← hosc k]; ring)).trans ((hL3 (idx k) ((le_max_right 1 _).trans hk)).2 (j k))⟩)
  exact (show (h - ODE.sturmHalfInt q 1 - γ₀ * c) * x + ODE.sturmHalfInt q x + (-h + γ₀ * c) =
    (h - ODE.sturmHalfInt q 1 - γ₀ * c) * x + ODE.sturmHalfInt q x - h + γ₀ * c by ring) ▸ hlim

/-- **Case (iii) nodal limit along `m ≡ 0 [MOD caseThreePeriod ξ₀]`**:
`(m + 1/2)^2 π^2 (x_m^j - (j + 1/2) / (m + 1/2)) → caseThreeLimitFn q h γ₀ ξ₀ x`. -/
theorem tendsto_caseThree_even {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (ξ₁ : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop) (hmod : ∀ k, idx k % caseThreePeriod ξ₀ = 0)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k))
      atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / ((idx k : ℝ) + 1 / 2)))
      atTop (𝓝 (caseThreeLimitFn q h γ₀ ξ₀ x)) := by
  rw [caseThreeLimitFn_apply]
  refine tendsto_caseThree_aux hq h γ₀ γ₁ hξ₀ ξ₁ hx j hidx (fun k ↦ ?_) hx_lim
  obtain ⟨_, z, hph⟩ := neg_one_pow_and_phase_even (by simpa [caseThreePeriod_def] using hmod k)
  rw [hph]; exact Real.cos_periodic.int_mul z _

/-- **Case (iii) nodal limit along `m ≡ 1 [MOD caseThreePeriod ξ₀]`**:
`(m + 1/2)^2 π^2 (x_m^j - (j + 1/2) / (m + 1/2)) → caseThreeLimitFnOdd q h γ₀ ξ₀ x`. -/
theorem tendsto_caseThree_odd {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (ξ₁ : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop) (hmod : ∀ k, idx k % caseThreePeriod ξ₀ = 1)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k))
      atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / ((idx k : ℝ) + 1 / 2)))
      atTop (𝓝 (caseThreeLimitFnOdd q h γ₀ ξ₀ x)) := by
  rw [caseThreeLimitFnOdd_apply]
  refine tendsto_caseThree_aux hq h γ₀ γ₁ hξ₀ ξ₁ hx j hidx (fun k ↦ ?_) hx_lim
  obtain ⟨_, z, hph⟩ := neg_one_pow_and_phase_odd (by simpa [caseThreePeriod_def] using hmod k)
  rw [hph]; exact Real.cos_periodic.int_mul z _

/-- Density along `m ≡ 0 [MOD caseThreePeriod ξ₀]` uniquely determines `caseThreeLimitFn` on
`[0, 1]`. -/
theorem caseThreeLimitFn_eq_of_dense {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h h' γ₀ γ₁ γ₀' γ₁' ξ₁ ξ₁' : ℝ} {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 0)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ n j =
        nodalZeroSeq q' (h' : WithTop ℝ) ⊤ γ₀' γ₁' (ξ₀ : ℝ) ξ₁' n j) :
    ∀ x ∈ Icc (0 : ℝ) 1, caseThreeLimitFn q h γ₀ ξ₀ x = caseThreeLimitFn q' h' γ₀' ξ₀ x := by
  intro x hx
  obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
    exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd0 hx
  have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
  have hmod' : ∀ k, idx k % caseThreePeriod ξ₀ = 0 := fun k ↦ by simpa using hmod k
  have hL := tendsto_caseThree_even hq h γ₀ γ₁ hξ₀ ξ₁ hx j hidx hmod' hlim
  have hev_eq : ∀ᶠ k in atTop,
      nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k) =
        nodalZeroSeq q' (h' : WithTop ℝ) ⊤ γ₀' γ₁' (ξ₀ : ℝ) ξ₁' (idx k) (j k) :=
    (hidx.eventually heq).mono fun k hk ↦ hk (j k) (hjS k)
  have hR := tendsto_caseThree_even hq' h' γ₀' γ₁' hξ₀ ξ₁' hx j hidx hmod' (hlim.congr' hev_eq)
  exact tendsto_nhds_unique hL (hR.congr' (hev_eq.mono fun k hk ↦ by dsimp only; rw [← hk]))

/-- Density along `m ≡ 1 [MOD caseThreePeriod ξ₀]` uniquely determines `caseThreeLimitFnOdd` on
`[0, 1]`. -/
theorem caseThreeLimitFnOdd_eq_of_dense {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h h' γ₀ γ₁ γ₀' γ₁' ξ₁ ξ₁' : ℝ} {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd1 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ n j =
        nodalZeroSeq q' (h' : WithTop ℝ) ⊤ γ₀' γ₁' (ξ₀ : ℝ) ξ₁' n j) :
    ∀ x ∈ Icc (0 : ℝ) 1, caseThreeLimitFnOdd q h γ₀ ξ₀ x = caseThreeLimitFnOdd q' h' γ₀' ξ₀ x := by
  intro x hx
  obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
    exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd1 hx
  have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
  have hmod' : ∀ k, idx k % caseThreePeriod ξ₀ = 1 := fun k ↦ by
    rw [hmod k]; exact Nat.mod_eq_of_lt (two_le_caseThreePeriod ξ₀)
  have hL := tendsto_caseThree_odd hq h γ₀ γ₁ hξ₀ ξ₁ hx j hidx hmod' hlim
  have hev_eq : ∀ᶠ k in atTop,
      nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k) =
        nodalZeroSeq q' (h' : WithTop ℝ) ⊤ γ₀' γ₁' (ξ₀ : ℝ) ξ₁' (idx k) (j k) :=
    (hidx.eventually heq).mono fun k hk ↦ hk (j k) (hjS k)
  have hR := tendsto_caseThree_odd hq' h' γ₀' γ₁' hξ₀ ξ₁' hx j hidx hmod' (hlim.congr' hev_eq)
  exact tendsto_nhds_unique hL (hR.congr' (hev_eq.mono fun k hk ↦ by dsimp only; rw [← hk]))

/-- **Theorem 3 (Case (iii) Uniqueness up to mean-zero shift)**: for `q, q' ∈ C¹([0, 1])` and
`ξ₀ ∈ (0, 1) ∩ ℚ`, dense common nodal zeros along `m ≡ 0` and `m ≡ 1` modulo `caseThreePeriod ξ₀`
imply `meanZeroPot q = meanZeroPot q'` on `[0, 1]`, `h = h'`, and `γ₀ = γ₀'`. -/
theorem theorem3_shift {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h h' γ₀ γ₁ γ₀' γ₁' ξ₁ ξ₁' : ℝ} {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 0)
    (hd1 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ n j =
        nodalZeroSeq q' (h' : WithTop ℝ) ⊤ γ₀' γ₁' (ξ₀ : ℝ) ξ₁' n j) :
    (∀ x ∈ Icc (0 : ℝ) 1, meanZeroPot q x = meanZeroPot q' x) ∧ h = h' ∧ γ₀ = γ₀' := by
  have hψ0 := caseThreeLimitFn_eq_of_dense hq hq' hξ₀ hd0 heq
  have hψ1 := caseThreeLimitFnOdd_eq_of_dense hq hq' hξ₀ hd1 heq
  have hev0 : γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) - h =
      γ₀' * Real.cos (π * (ξ₀ : ℝ) / 2) - h' := by
    simpa only [caseThreeLimitFn_zero] using hψ0 0 ⟨le_rfl, zero_le_one⟩
  have hodd0 : γ₀ * Real.cos (3 * π * (ξ₀ : ℝ) / 2) - h =
      γ₀' * Real.cos (3 * π * (ξ₀ : ℝ) / 2) - h' := by
    simpa only [caseThreeLimitFnOdd_zero] using hψ1 0 ⟨le_rfl, zero_le_one⟩
  have hQ_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      ODE.sturmHalfInt (meanZeroPot q) x = ODE.sturmHalfInt (meanZeroPot q') x := fun x hx ↦ by
    have hψx := hψ0 x hx
    rw [caseThreeLimitFn_eq_meanZeroPot hq.continuousOn h γ₀ ξ₀ hx,
      caseThreeLimitFn_eq_meanZeroPot hq'.continuousOn h' γ₀' ξ₀ hx,
      caseThreeLimitFn_apply, caseThreeLimitFn_apply, ODE.sturmHalfInt_def (meanZeroPot q) 1,
      integral_meanZeroPot hq.continuousOn, ODE.sturmHalfInt_def (meanZeroPot q') 1,
      integral_meanZeroPot hq'.continuousOn, mul_zero] at hψx
    linear_combination hψx + hev0 * (x - 1)
  have hq_shift := meanZeroPot_eqOn_of_sturmHalfInt_eq hq.continuousOn hq'.continuousOn hQ_eq
  have hγ₀ : γ₀ = γ₀' := by
    rcases mul_eq_zero.1 (show (γ₀ - γ₀') *
        (Real.cos (π * (ξ₀ : ℝ) / 2) - Real.cos (3 * π * (ξ₀ : ℝ) / 2)) = 0 by linarith) with c | c
    · linarith
    · exact absurd c (cos_half_sub_cos_three_half_pos hξ₀).ne'
  exact ⟨hq_shift, by subst hγ₀; linarith, hγ₀⟩

/-- **Theorem 3 (Case (iii) Uniqueness)**: under `∫ t in 0..1, q t = 0` and `∫ t in 0..1, q' t = 0`,
dense common nodal zeros along `m ≡ 0` and `m ≡ 1` modulo `caseThreePeriod ξ₀` uniquely determine
`q` on `[0, 1]`, `h`, and `γ₀`. -/
theorem theorem3 {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    (hq_int : ∫ t in (0 : ℝ)..1, q t = 0) (hq'_int : ∫ t in (0 : ℝ)..1, q' t = 0)
    {h h' γ₀ γ₁ γ₀' γ₁' ξ₁ ξ₁' : ℝ} {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 0)
    (hd1 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ n j =
        nodalZeroSeq q' (h' : WithTop ℝ) ⊤ γ₀' γ₁' (ξ₀ : ℝ) ξ₁' n j) :
    (∀ x ∈ Icc (0 : ℝ) 1, q x = q' x) ∧ h = h' ∧ γ₀ = γ₀' := by
  obtain ⟨hq_shift, hh, hγ₀⟩ := theorem3_shift hq hq' hξ₀ hd0 hd1 heq
  refine ⟨fun x hx ↦ ?_, hh, hγ₀⟩
  simpa only [meanZeroPot_apply, hq_int, hq'_int, sub_zero] using hq_shift x hx

/-- **Theorem 3 Reconstruction**: if `ψ : ℝ → ℝ` agrees on `[0, 1]` with the Case (iii) nodal limit
along `m ≡ 0 [MOD caseThreePeriod ξ₀]`, then `ψ` reconstructs `meanZeroPot q` on `(0, 1)` and
`γ₀ cos(π ξ₀ / 2) - h = ψ 0`. -/
theorem theorem3_reconstruction {q ψ : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    {h γ₀ γ₁ ξ₁ : ℝ} {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 0)
    (hψ_lim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ (idx : ℕ → ℕ) (j : ∀ k, Fin (idx k)),
      Tendsto idx atTop atTop → (∀ k, idx k % caseThreePeriod ξ₀ = 0) →
      (∀ k, j k ∈ S (idx k)) →
      Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k))
        atTop (𝓝 x) →
      Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / ((idx k : ℝ) + 1 / 2))) atTop (𝓝 (ψ x))) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv ψ x + ψ 0) = meanZeroPot q x) ∧
      γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) - h = ψ 0 ∧
      γ₀ = (ψ 0 + h) / Real.cos (π * (ξ₀ : ℝ) / 2) ∧
      h = γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) - ψ 0 := by
  have hψ_eq : ∀ x ∈ Icc (0 : ℝ) 1, ψ x = caseThreeLimitFn q h γ₀ ξ₀ x := fun x hx ↦ by
    obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
      exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd0 hx
    have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
    have hmod' : ∀ k, idx k % caseThreePeriod ξ₀ = 0 := fun k ↦ by simpa using hmod k
    exact tendsto_nhds_unique (hψ_lim x hx idx j hidx hmod' hjS hlim)
      (tendsto_caseThree_even hq h γ₀ γ₁ hξ₀ ξ₁ hx j hidx hmod' hlim)
  have hψ0 : ψ 0 = γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) - h :=
    (hψ_eq 0 ⟨le_rfl, zero_le_one⟩).trans (caseThreeLimitFn_zero q h γ₀ ξ₀)
  refine ⟨fun x hx ↦ ?_, hψ0.symm, ?_, by linarith⟩
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2)
      fun y hy ↦ hψ_eq y hy), hψ0, ← caseThreeLimitFn_zero q h γ₀ ξ₀]
    exact caseThreeLimitFn_deriv_reconstruction hq.continuousOn h γ₀ ξ₀ hx
  · rw [eq_div_iff (cos_half_pi_rat_pos hξ₀).ne']; linarith

/-- Theorem 3 potential reconstruction under `∫ t in 0..1, q t = 0`:
`2 * (deriv ψ x + ψ 0) = q x` on `(0, 1)`. -/
theorem theorem3_reconstruction_of_integral_zero {q ψ : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq_int : ∫ t in (0 : ℝ)..1, q t = 0)
    {h γ₀ γ₁ ξ₁ : ℝ} {ξ₀ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (caseThreePeriod ξ₀) 0)
    (hψ_lim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ (idx : ℕ → ℕ) (j : ∀ k, Fin (idx k)),
      Tendsto idx atTop atTop → (∀ k, idx k % caseThreePeriod ξ₀ = 0) →
      (∀ k, j k ∈ S (idx k)) →
      Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k))
        atTop (𝓝 x) →
      Tendsto (fun k ↦ ((idx k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
        (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ (ξ₀ : ℝ) ξ₁ (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / ((idx k : ℝ) + 1 / 2))) atTop (𝓝 (ψ x))) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv ψ x + ψ 0) = q x) ∧
      γ₀ * Real.cos (π * (ξ₀ : ℝ) / 2) - h = ψ 0 := by
  obtain ⟨hrec, hψ0, _⟩ := theorem3_reconstruction hq hξ₀ hd0 hψ_lim
  exact ⟨fun x hx ↦ by simpa only [meanZeroPot_apply, hq_int, sub_zero] using hrec x hx, hψ0⟩

/-- Smooth mean-zero potential `x ↦ sin(π x) - 2 / π` from Example 3 (`arXiv:2202.03336`). -/
def ex3Pot (x : ℝ) : ℝ :=
  Real.sin (π * x) - 2 / π

/-- Definitional unfolding of `ex3Pot`. -/
theorem ex3Pot_def : ex3Pot = fun x ↦ Real.sin (π * x) - 2 / π := by rfl

/-- Pointwise evaluation formula for `ex3Pot`. -/
@[simp, grind =]
theorem ex3Pot_apply (x : ℝ) : ex3Pot x = Real.sin (π * x) - 2 / π := by rfl

private lemma continuous_ex3Pot : Continuous ex3Pot := by
  rw [ex3Pot_def]
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub continuous_const

/-- `ex3Pot` is `C¹` on `[0, 1]`. -/
theorem contDiffOn_ex3Pot : ContDiffOn ℝ 1 ex3Pot (Icc 0 1) := by
  rw [ex3Pot_def]
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).contDiffOn

private lemma integral_ex3Pot_eq (x : ℝ) :
    ∫ t in (0 : ℝ)..x, ex3Pot t = (1 - Real.cos (π * x)) / π - (2 / π) * x := by
  let G : ℝ → ℝ := fun t ↦ (1 - Real.cos (π * t)) / π - (2 / π) * t
  have hG : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt G (ex3Pot t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos (π * s)) / π) (Real.sin (π * t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_cos (π * t)).comp t
        ((hasDerivAt_id t).const_mul π))).div_const π).congr_deriv
          (by field_simp [Real.pi_ne_zero]; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 / π) * s) (2 / π) t :=
      ((hasDerivAt_id t).const_mul (2 / π)).congr_deriv (mul_one _)
    exact (h1.sub h2).congr_deriv (ex3Pot_apply t).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (continuous_ex3Pot.intervalIntegrable 0 x)]
  dsimp only [G]; rw [mul_zero, Real.cos_zero]; ring

private lemma sturmHalfInt_ex3Pot (x : ℝ) :
    ODE.sturmHalfInt ex3Pot x = -(Real.cos (π * x) - 1) / (2 * π) - x / π := by
  rw [ODE.sturmHalfInt_def, integral_ex3Pot_eq]; field_simp [Real.pi_ne_zero]; ring

/-- `ex3Pot` has zero mean on `[0, 1]`: `∫ t in 0..1, ex3Pot t = 0`. -/
theorem integral_ex3Pot : ∫ t in (0 : ℝ)..1, ex3Pot t = 0 := by
  rw [integral_ex3Pot_eq, mul_one, Real.cos_pi]; field_simp [Real.pi_ne_zero]; ring

/-- Example 3 period: `caseThreePeriod (2 / 3) = 6`. -/
theorem ex3_period : caseThreePeriod (2 / 3 : ℚ) = 6 := by
  rw [caseThreePeriod_def]; norm_num

/-- Closed-form evaluation of `caseThreeLimitFn ex3Pot 1 2 (2 / 3)`. -/
theorem ex3_limitFn (x : ℝ) :
    caseThreeLimitFn ex3Pot 1 2 (2 / 3 : ℚ) x =
      (1 - 2 * Real.cos (π / 3)) * x - 1 + 2 * Real.cos (π / 3) -
        (Real.cos (π * x) - 1) / (2 * π) - x / π := by
  have hQ1 : ODE.sturmHalfInt ex3Pot 1 = 0 := by
    rw [ODE.sturmHalfInt_def, integral_ex3Pot, mul_zero]
  rw [caseThreeLimitFn_apply, hQ1, sturmHalfInt_ex3Pot x,
    show π * ((2 / 3 : ℚ) : ℝ) / 2 = π / 3 by push_cast; ring]
  ring

/-- **Example 3 nodal asymptotic expansion (`main.tex:897–904`)**: the interior nodal zeros of
`(ex3Pot, h = 1, H = ∞, γ₀ = 2, ξ₀ = 2 / 3)` satisfy the displayed expansion up to `O(n⁻³)`. -/
theorem ex3_nodal_asymp (γ₁ ξ₁ : ℝ) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀, ∀ j : Fin n,
      let x := nodalZeroSeq ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤ 2 γ₁ ((2 / 3 : ℚ) : ℝ) ξ₁ n j
      let a := ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)
      |x - (a + (1 - 2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π)) *
            (((j : ℝ) + 1 / 2) / (((n : ℝ) + 1 / 2) ^ 3 * π ^ 2)) -
          1 / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) +
          2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) -
          (Real.cos ((((j : ℝ) + 1 / 2) * π) / ((n : ℝ) + 1 / 2)) - 1) /
            (2 * ((n : ℝ) + 1 / 2) ^ 2 * π ^ 3) -
          ((j : ℝ) + 1 / 2) / (((n : ℝ) + 1 / 2) ^ 3 * π ^ 3))| ≤ C / (n : ℝ) ^ 3 := by
  have hξ₀ : ((2 / 3 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨N₀, C₀, hC₀, hL3⟩ := lemma3_caseThree contDiffOn_ex3Pot 1 2 γ₁ hξ₀ ξ₁
  obtain ⟨L, hL, hLip⟩ := exists_sturmHalfInt_lipschitz contDiffOn_ex3Pot.continuousOn
  have hQ1 : ODE.sturmHalfInt ex3Pot 1 = 0 := by
    rw [ODE.sturmHalfInt_def, integral_ex3Pot, mul_zero]
  refine ⟨max 1 N₀, C₀ + (L * ((3 + L + 3) / π ^ 2 + C₀)) / π ^ 2, by positivity, fun n hn j ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  obtain ⟨hnod, hjs⟩ := hL3 n ((le_max_right 1 _).trans hn)
  have hj := hjs j
  set x := nodalZeroSeq ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤ 2 γ₁ ((2 / 3 : ℚ) : ℝ) ξ₁ n j
  set a := ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hnod.2.1 j)
  have ha_icc : a ∈ Icc (0 : ℝ) 1 := by
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  let A_n : ℝ := 1 - 2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π)
  let B_n : ℝ := -1 + 2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π)
  have hc_bd : |2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hA_bd : |A_n| ≤ 3 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have hB_bd : |B_n| ≤ 3 :=
    (abs_add_le _ _).trans (by have h1 : |(-1 : ℝ)| = 1 := by norm_num
                               linarith)
  have hph_id : ((n : ℝ) + 1 / 2) * π * ((2 / 3 : ℚ) : ℝ) = (2 * (n : ℝ) + 1) / 3 * π := by
    push_cast; ring
  have hasymp : |x - (a + (A_n * a + ODE.sturmHalfInt ex3Pot x + B_n) /
      (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))| ≤ C₀ / (n : ℝ) ^ 3 :=
    (le_of_eq (by congr 1; dsimp only [A_n, B_n]; rw [hQ1, hph_id]; ring)).trans hj
  have hrep := nodal_halfInt_grid_replace hL hLip hn1 hC₀ hx_icc ha_icc hA_bd hB_bd hasymp
  have hd1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hQa_id : ODE.sturmHalfInt ex3Pot a / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) =
      -(Real.cos ((((j : ℝ) + 1 / 2) * π) / ((n : ℝ) + 1 / 2)) - 1) /
          (2 * ((n : ℝ) + 1 / 2) ^ 2 * π ^ 3) -
        ((j : ℝ) + 1 / 2) / (((n : ℝ) + 1 / 2) ^ 3 * π ^ 3) := by
    rw [sturmHalfInt_ex3Pot a,
      show π * a = (((j : ℝ) + 1 / 2) * π) / ((n : ℝ) + 1 / 2) by dsimp only [a]; field_simp [hd1]]
    dsimp only [a]; field_simp [Real.pi_ne_zero, hd1]
  dsimp only
  refine (le_of_eq ?_).trans hrep
  congr 1
  rw [show ((j : ℝ) + 1 / 2) / (((n : ℝ) + 1 / 2) ^ 3 * π ^ 2) =
    a / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) by dsimp only [a]; field_simp [hd1, Real.pi_ne_zero]]
  dsimp only [A_n, B_n]
  linear_combination hQa_id + (by field_simp [hd1, Real.pi_ne_zero]; ring :
    (a + (1 - 2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π)) *
        (a / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) -
      1 / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) +
      2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) +
      ODE.sturmHalfInt ex3Pot a / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) =
    a + ((1 - 2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π)) * a + ODE.sturmHalfInt ex3Pot a +
      (-1 + 2 * Real.cos ((2 * (n : ℝ) + 1) / 3 * π))) / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))

/-- **Example 3 (`arXiv:2202.03336` Section 3.3)**: closed-form evaluation of `ψ`, potential
reconstruction `2 * (deriv ψ x + ψ 0) = ex3Pot x`, recovery `2 * ψ 0 + 2 = 2`, and nodal shift
convergence along `m = 6 * (k + 1)`. -/
theorem example3 (γ₁ ξ₁ : ℝ) :
    let ψ := caseThreeLimitFn ex3Pot 1 2 (2 / 3 : ℚ)
    (∀ x : ℝ, ψ x = (1 - 2 * Real.cos (π / 3)) * x - 1 + 2 * Real.cos (π / 3) -
        (Real.cos (π * x) - 1) / (2 * π) - x / π) ∧
      ψ 0 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv ψ x + ψ 0) = ex3Pot x) ∧
      2 * ψ 0 + 2 = 2 ∧
      ∀ {x : ℝ} {j : ∀ k : ℕ, Fin (6 * (k + 1))},
        x ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun k ↦ nodalZeroSeq ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤ 2 γ₁ ((2 / 3 : ℚ) : ℝ) ξ₁
          (6 * (k + 1)) (j k)) atTop (𝓝 x) →
        Tendsto (fun k ↦ (((6 * (k + 1) : ℕ) : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
          (nodalZeroSeq ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤ 2 γ₁ ((2 / 3 : ℚ) : ℝ) ξ₁
            (6 * (k + 1)) (j k) -
            ((j k : ℝ) + 1 / 2) / (((6 * (k + 1) : ℕ) : ℝ) + 1 / 2))) atTop (𝓝 (ψ x)) := by
  dsimp only
  have hξ₀ : (2 / 3 : ℚ) ∈ Ioo (0 : ℚ) 1 := by norm_num
  refine ⟨ex3_limitFn, ?_, ?_, ?_, fun {x j} hx hlim ↦ ?_⟩
  · rw [caseThreeLimitFn_zero, show π * ((2 / 3 : ℚ) : ℝ) / 2 = π / 3 by push_cast; ring,
      Real.cos_pi_div_three]; ring
  · intro x hx
    exact caseThreeLimitFn_deriv_reconstruction_of_integral_zero contDiffOn_ex3Pot.continuousOn
      integral_ex3Pot 1 2 (2 / 3 : ℚ) hx
  · rw [caseThreeLimitFn_zero, show π * ((2 / 3 : ℚ) : ℝ) / 2 = π / 3 by push_cast; ring,
      Real.cos_pi_div_three]; ring
  · have hidx : Tendsto (fun k : ℕ ↦ 6 * (k + 1)) atTop atTop :=
      (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
    have hmod : ∀ k : ℕ, (6 * (k + 1)) % caseThreePeriod (2 / 3 : ℚ) = 0 := fun k ↦ by
      rw [ex3_period]; omega
    exact tendsto_caseThree_even contDiffOn_ex3Pot 1 2 γ₁ hξ₀ ξ₁ hx j hidx hmod hlim

/-- **Joint intended-domain non-vacuity for Theorem 3**: all hypotheses of `theorem3` hold jointly
on `ex3Pot x = sin(π x) - 2 / π` with `h = 1, γ₀ = 2, ξ₀ = 2 / 3` and `S _ = univ` modulo `6`. -/
theorem example3_theorem3_nonvacuous :
    ContDiffOn ℝ 1 ex3Pot (Icc 0 1) ∧
      (∫ t in (0 : ℝ)..1, ex3Pot t = 0) ∧
      (2 / 3 : ℚ) ∈ Ioo (0 : ℚ) 1 ∧
      IsDenseNodalMod (fun _ ↦ univ) ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 ((2 / 3 : ℚ) : ℝ)
        (1 / 2) 6 0 ∧
      IsDenseNodalMod (fun _ ↦ univ) ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 ((2 / 3 : ℚ) : ℝ)
        (1 / 2) 6 1 := by
  have hξ₀_icc : ((2 / 3 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hξ₁_icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨contDiffOn_ex3Pot, integral_ex3Pot, by norm_num, ?_, ?_⟩
  · exact isDenseNodalMod_univ contDiffOn_ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤
      (Or.inl WithTop.coe_ne_top) 2 1 hξ₀_icc hξ₁_icc (by norm_num : 0 < 6) 0
  · exact isDenseNodalMod_univ contDiffOn_ex3Pot ((1 : ℝ) : WithTop ℝ) ⊤
      (Or.inl WithTop.coe_ne_top) 2 1 hξ₀_icc hξ₁_icc (by norm_num : 0 < 6) 1

end CaseThree

end Papers.arxiv_2202_03336
