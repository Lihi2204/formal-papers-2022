module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yukihiko Nakata, "Period two solution for a class of distributed delay differential equations",
arXiv:2207.13615v3 (2025-02-26), https://arxiv.org/abs/2207.13615v3. Original paper copyright
(c) 2022
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Jacobi Elliptic Identities and Parameter Solvability

Identities, period characterizations, half-period integrals, and elliptic-parameter monotonicity
and solvability results used in the analysis of special symmetric period-2 solutions for
distributed delay differential equations (`main.tex`,
`arXiv:2207.13615v3`, `2025-02-26`).

## Main declarations

- **Algebraic and positivity bounds**:
  `Papers.arxiv_2207_13615.jacobiDn_sq_sub_sq_mul_jacobiCn_sq`,
  `Papers.arxiv_2207_13615.sq_mul_jacobiCn_sq_lt_jacobiDn_sq`,
  `Papers.arxiv_2207_13615.abs_mul_jacobiCn_lt_jacobiDn`,
  `Papers.arxiv_2207_13615.jacobiDn_add_mul_jacobiCn_pos`,
  `Papers.arxiv_2207_13615.jacobiDn_sub_mul_jacobiCn_pos`.
- **Level sets and minimal period of `cn`**:
  `Papers.arxiv_2207_13615.jacobiCn_eq_one_iff`,
  `Papers.arxiv_2207_13615.isLeast_jacobiCn_period`.
- **Half-period integrals and complete integral inequality**:
  `Papers.arxiv_2207_13615.integral_jacobiDn_sq_two_mul_legendreK`,
  `Papers.arxiv_2207_13615.integral_jacobiDn_mul_jacobiCn_two_mul_legendreK`,
  `Papers.arxiv_2207_13615.one_sub_sq_mul_legendreK_lt_legendreEc`.
- **Pendulum parameter solvability**:
  `Papers.arxiv_2207_13615.exists_legendreK_eq_iff`,
  `Papers.arxiv_2207_13615.existsUnique_legendreK_eq`.
- **Logistic parameter function and unique solvability**:
  `Papers.arxiv_2207_13615.nakataParamFn`,
  `Papers.arxiv_2207_13615.nakataParamFn_def`,
  `Papers.arxiv_2207_13615.nakataParamFn_zero`,
  `Papers.arxiv_2207_13615.nakataParamFn_pos`,
  `Papers.arxiv_2207_13615.hasDerivAt_nakataParamFn`,
  `Papers.arxiv_2207_13615.continuousOn_nakataParamFn`,
  `Papers.arxiv_2207_13615.strictMonoOn_nakataParamFn`,
  `Papers.arxiv_2207_13615.tendsto_nakataParamFn_nhdsLT_one`,
  `Papers.arxiv_2207_13615.exists_nakataParamFn_eq_iff`,
  `Papers.arxiv_2207_13615.existsUnique_nakataParamFn_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2207.13615v3`, `2025-02-26`):

- Section 5.1: `exists_legendreK_eq_iff`,
  `existsUnique_legendreK_eq`.
- Section 5.2: `jacobiDn_sq_sub_sq_mul_jacobiCn_sq`,
  `jacobiDn_add_mul_jacobiCn_pos`, `jacobiDn_sub_mul_jacobiCn_pos`,
  `isLeast_jacobiCn_period`, `integral_jacobiDn_sq_two_mul_legendreK`,
  `integral_jacobiDn_mul_jacobiCn_two_mul_legendreK`, `nakataParamFn`,
  `exists_nakataParamFn_eq_iff`, `existsUnique_nakataParamFn_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13615

open Filter Set
open scoped Topology

/-! ### Algebraic and positivity identities for Jacobi elliptic functions -/

/-- Fundamental relation between `dn` and `cn`: `dn²(u, k) - k² cn²(u, k) = 1 - k²` for
`k ^ 2 ≤ 1`. -/
theorem jacobiDn_sq_sub_sq_mul_jacobiCn_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    TauCeti.Real.jacobiDn k u ^ 2 - k ^ 2 * TauCeti.Real.jacobiCn k u ^ 2 = 1 - k ^ 2 := by
  have hdn : TauCeti.Real.jacobiDn k u ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSn k u ^ 2 :=
    TauCeti.Real.jacobiDn_sq hk u
  have hsn : TauCeti.Real.jacobiSn k u ^ 2 = 1 - TauCeti.Real.jacobiCn k u ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k u]
  rw [hdn, hsn]
  ring

/-- Strict inequality `k² cn²(u, k) < dn²(u, k)` for `k ^ 2 < 1`. -/
theorem sq_mul_jacobiCn_sq_lt_jacobiDn_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    k ^ 2 * TauCeti.Real.jacobiCn k u ^ 2 < TauCeti.Real.jacobiDn k u ^ 2 := by
  linarith [jacobiDn_sq_sub_sq_mul_jacobiCn_sq hk.le u]

/-- Strict magnitude bound `|k| * |cn(u, k)| < dn(u, k)` for `k ^ 2 < 1`. -/
theorem abs_mul_jacobiCn_lt_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    |k| * |TauCeti.Real.jacobiCn k u| < TauCeti.Real.jacobiDn k u := by
  have hsq : (|k| * |TauCeti.Real.jacobiCn k u|) ^ 2 < TauCeti.Real.jacobiDn k u ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
    exact sq_mul_jacobiCn_sq_lt_jacobiDn_sq hk u
  exact lt_of_pow_lt_pow_left₀ 2 (TauCeti.Real.jacobiDn_nonneg k u) hsq

/-- Positivity of `dn(u, k) + k cn(u, k)` for `k ^ 2 < 1`. -/
theorem jacobiDn_add_mul_jacobiCn_pos {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    0 < TauCeti.Real.jacobiDn k u + k * TauCeti.Real.jacobiCn k u := by
  have habs : |k * TauCeti.Real.jacobiCn k u| < TauCeti.Real.jacobiDn k u := by
    rw [abs_mul]
    exact abs_mul_jacobiCn_lt_jacobiDn hk u
  linarith [(abs_lt.mp habs).1]

/-- Positivity of `dn(u, k) - k cn(u, k)` for `k ^ 2 < 1`. -/
theorem jacobiDn_sub_mul_jacobiCn_pos {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    0 < TauCeti.Real.jacobiDn k u - k * TauCeti.Real.jacobiCn k u := by
  have habs : |k * TauCeti.Real.jacobiCn k u| < TauCeti.Real.jacobiDn k u := by
    rw [abs_mul]
    exact abs_mul_jacobiCn_lt_jacobiDn hk u
  linarith [(abs_lt.mp habs).2]

/-! ### Level sets and minimal period of `cn` -/

/-- For `k ^ 2 < 1`, `cn(u, k) = 1` if and only if `u = 4 n K(k)` for some integer `n`. -/
theorem jacobiCn_eq_one_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    TauCeti.Real.jacobiCn k u = 1 ↔ ∃ n : ℤ, u = n * (4 * TauCeti.Real.legendreK k) := by
  rw [TauCeti.Real.jacobiCn_def, Real.cos_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  have h := TauCeti.Real.legendreF_int_mul_pi hk (2 * n)
  push_cast at h
  have hn : (n : ℝ) * (2 * Real.pi) = 2 * (n : ℝ) * Real.pi := by ring
  rw [eq_comm, TauCeti.Real.jacobiAm_eq_iff hk, hn, h]
  constructor <;> rintro rfl <;> ring

/-- For `k ^ 2 < 1`, `4 K(k)` is the least positive period of `cn(·, k)`. -/
theorem isLeast_jacobiCn_period {k : ℝ} (hk : k ^ 2 < 1) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (TauCeti.Real.jacobiCn k) p}
      (4 * TauCeti.Real.legendreK k) := by
  have hK := TauCeti.Real.legendreK_pos hk
  refine ⟨⟨by positivity, TauCeti.Real.jacobiCn_periodic hk⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  have hp1 : TauCeti.Real.jacobiCn k p = 1 := by simpa using hper 0
  obtain ⟨n, hn⟩ := (jacobiCn_eq_one_iff hk).1 hp1
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have hpos_int : (0 : ℤ) < n := Int.cast_pos.1 hn0
    exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  nlinarith

/-! ### Half-period integrals and complete integral inequality -/

/-- For `k ^ 2 < 1`, the integral of `dn²(u, k)` over `[0, 2 K(k)]` equals `2 E(k)`. -/
theorem integral_jacobiDn_sq_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ u in (0 : ℝ)..2 * TauCeti.Real.legendreK k, TauCeti.Real.jacobiDn k u ^ 2 =
      2 * TauCeti.Real.legendreEc k := by
  let g : ℝ → ℝ := fun φ ↦ (1 - k ^ 2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  have hcomp : ∫ u in (0 : ℝ)..2 * TauCeti.Real.legendreK k,
      (g ∘ TauCeti.Real.jacobiAm k) u * TauCeti.Real.jacobiDn k u =
      ∫ φ in TauCeti.Real.jacobiAm k 0..TauCeti.Real.jacobiAm k (2 * TauCeti.Real.legendreK k),
        g φ :=
    intervalIntegral.integral_comp_mul_deriv
      (fun u _ ↦ TauCeti.Real.hasDerivAt_jacobiAm hk u)
      (TauCeti.Real.continuous_jacobiDn k).continuousOn
      (TauCeti.Real.continuous_legendreE_integrand k)
  have hlhs : ∫ u in (0 : ℝ)..2 * TauCeti.Real.legendreK k, TauCeti.Real.jacobiDn k u ^ 2 =
      ∫ u in (0 : ℝ)..2 * TauCeti.Real.legendreK k,
        (g ∘ TauCeti.Real.jacobiAm k) u * TauCeti.Real.jacobiDn k u := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Function.comp_apply, g]
    rw [← Real.sqrt_eq_rpow, ← TauCeti.Real.jacobiSn_def, ← TauCeti.Real.jacobiDn_def, sq]
  have ham : TauCeti.Real.jacobiAm k (2 * TauCeti.Real.legendreK k) = Real.pi := by
    simpa [TauCeti.Real.jacobiAm_zero] using TauCeti.Real.jacobiAm_add_two_mul_legendreK hk 0
  rw [hlhs, hcomp, TauCeti.Real.jacobiAm_zero, ham, ← TauCeti.Real.legendreE_def]
  simpa using TauCeti.Real.legendreE_add_pi 0 k

/-- For `k ^ 2 < 1`, the integral of `dn(u, k) cn(u, k)` over `[0, 2 K(k)]` vanishes. -/
theorem integral_jacobiDn_mul_jacobiCn_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ u in (0 : ℝ)..2 * TauCeti.Real.legendreK k,
      TauCeti.Real.jacobiDn k u * TauCeti.Real.jacobiCn k u = 0 := by
  have hderiv : ∀ u ∈ uIcc 0 (2 * TauCeti.Real.legendreK k),
      HasDerivAt (TauCeti.Real.jacobiSn k)
        (TauCeti.Real.jacobiDn k u * TauCeti.Real.jacobiCn k u) u := fun u _ ↦ by
    simpa only [mul_comm] using TauCeti.Real.hasDerivAt_jacobiSn hk u
  have hint : IntervalIntegrable
      (fun u ↦ TauCeti.Real.jacobiDn k u * TauCeti.Real.jacobiCn k u)
      MeasureTheory.volume 0 (2 * TauCeti.Real.legendreK k) :=
    ((TauCeti.Real.continuous_jacobiDn k).mul
      (TauCeti.Real.continuous_jacobiCn k)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2K : TauCeti.Real.jacobiSn k (2 * TauCeti.Real.legendreK k) = 0 := by
    simpa using TauCeti.Real.jacobiSn_antiperiodic hk 0
  rw [h2K, TauCeti.Real.jacobiSn_zero, sub_zero]

/-- Strict inequality `(1 - k²) K(k) < E(k)` for nonzero moduli `k` with `k ^ 2 < 1`. -/
theorem one_sub_sq_mul_legendreK_lt_legendreEc {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ^ 2 < 1) :
    (1 - k ^ 2) * TauCeti.Real.legendreK k < TauCeti.Real.legendreEc k := by
  rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreEc_def,
    TauCeti.Real.legendreF_def, TauCeti.Real.legendreE_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_div_two_pos
    ((TauCeti.Real.continuous_legendreF_integrand hk1).const_mul _).continuousOn
    (TauCeti.Real.continuous_legendreE_integrand k).continuousOn ?_ ?_
  · intro θ _
    have hΔ : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_le_one θ, mul_nonneg (sub_nonneg.2 hk1.le) (sq_nonneg (Real.sin θ))]
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, ← Real.sqrt_eq_rpow,
      mul_inv_le_iff₀ (Real.sqrt_pos.2 hΔ)]
    nlinarith [Real.sq_sqrt hΔ.le, mul_nonneg (sq_nonneg k) (sub_nonneg.2 (Real.sin_sq_le_one θ))]
  · refine ⟨0, left_mem_Icc.2 Real.pi_div_two_pos.le, ?_⟩
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
    simp [hk2]

/-! ### Pendulum parameter solvability -/

/-- For `r > π² / 2`, there is a unique `k ∈ (0, 1)` solving `2 K(k) / √(2r) = 1`. -/
theorem existsUnique_legendreK_eq {r : ℝ} (hr : Real.pi ^ 2 / 2 < r) :
    ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧
      2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1 := by
  have hrpos : 0 < r := lt_trans (by positivity) hr
  have hsqrt_pos : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.2 (by positivity)
  have hpi_lt_sqrt : Real.pi < Real.sqrt (2 * r) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  set target : ℝ := Real.sqrt (2 * r) / 2
  have h0 : TauCeti.Real.legendreK 0 < target := by
    rw [TauCeti.Real.legendreK_zero]
    dsimp [target]
    linarith
  obtain ⟨b, htb, hb⟩ :=
    ((TauCeti.Real.tendsto_legendreK_nhdsLT_one.eventually_gt_atTop target).and
      (Ioo_mem_nhdsLT one_pos)).exists
  have hsub : Icc (0 : ℝ) b ⊆ {k : ℝ | k ^ 2 < 1} := fun k hk ↦ by
    rw [mem_ofPred_eq]
    nlinarith [hk.1, hk.2, hb.2]
  have hcont : ContinuousOn TauCeti.Real.legendreK (Icc 0 b) :=
    TauCeti.Real.continuousOn_legendreK.mono hsub
  obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Ioo hb.1.le hcont ⟨h0, htb⟩
  have hk0 : 0 < k := hk_mem.1
  have hk1 : k < 1 := hk_mem.2.trans hb.2
  refine ⟨k, ⟨⟨hk0, hk1⟩, ?_⟩, ?_⟩
  · rw [hk_eq]
    dsimp [target]
    field_simp [hsqrt_pos.ne']
  · rintro k' ⟨hk', heq⟩
    have hKk' : TauCeti.Real.legendreK k' = target := by
      have heq' : 2 * TauCeti.Real.legendreK k' = Real.sqrt (2 * r) := by
        rwa [div_eq_one_iff_eq hsqrt_pos.ne'] at heq
      dsimp [target]
      linarith
    have hKeq : TauCeti.Real.legendreK k' = TauCeti.Real.legendreK k := by
      rw [hk_eq, hKk']
    exact TauCeti.Real.strictMonoOn_legendreK.injOn
      ⟨hk'.1.le, hk'.2⟩ ⟨hk0.le, hk1⟩ hKeq

/-- For `r > 0`, the equation `2 K(k) / √(2r) = 1` has a solution `k ∈ (0, 1)` if and only if
`r > π² / 2`. -/
theorem exists_legendreK_eq_iff {r : ℝ} (hr : 0 < r) :
    (∃ k ∈ Set.Ioo (0 : ℝ) 1,
      2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1) ↔
      Real.pi ^ 2 / 2 < r := by
  constructor
  · rintro ⟨k, hk, heq⟩
    have hsqrt_pos : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.2 (by positivity)
    have hpi_lt : Real.pi / 2 < TauCeti.Real.legendreK k := by
      rw [← TauCeti.Real.legendreK_zero]
      exact TauCeti.Real.strictMonoOn_legendreK ⟨le_rfl, zero_lt_one⟩ ⟨hk.1.le, hk.2⟩ hk.1
    have hsqrt_gt : Real.pi < Real.sqrt (2 * r) := by
      have heq' : 2 * TauCeti.Real.legendreK k = Real.sqrt (2 * r) := by
        rwa [div_eq_one_iff_eq hsqrt_pos.ne'] at heq
      linarith
    have hsq : Real.pi ^ 2 < Real.sqrt (2 * r) ^ 2 :=
      pow_lt_pow_left₀ hsqrt_gt Real.pi_pos.le two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  · intro hrpi
    obtain ⟨k, hk, -⟩ := existsUnique_legendreK_eq hrpi
    exact ⟨k, hk.1, hk.2⟩

/-! ### Logistic parameter function and unique solvability -/

/-- Parameter relation `k ↦ 2 K(k) (2 E(k) - (1 - k²) K(k))` for the logistic distributed delay
equation. -/
noncomputable def nakataParamFn (k : ℝ) : ℝ :=
  2 * TauCeti.Real.legendreK k *
    (2 * TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k)

/-- Definitional expansion of `nakataParamFn`. -/
theorem nakataParamFn_def (k : ℝ) :
    nakataParamFn k =
      2 * TauCeti.Real.legendreK k *
        (2 * TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) :=
  rfl

/-- Value of `nakataParamFn` at modulus `k = 0`: `nakataParamFn 0 = π² / 2`. -/
@[simp]
theorem nakataParamFn_zero : nakataParamFn 0 = Real.pi ^ 2 / 2 := by
  rw [nakataParamFn_def, TauCeti.Real.legendreK_zero, TauCeti.Real.legendreEc_zero]
  ring

/-- Positivity of `nakataParamFn k` for `k ^ 2 < 1`. -/
theorem nakataParamFn_pos {k : ℝ} (hk : k ^ 2 < 1) : 0 < nakataParamFn k := by
  have hK := TauCeti.Real.legendreK_pos hk
  have hE := TauCeti.Real.legendreEc_pos k
  have hle := TauCeti.Real.one_sub_sq_mul_legendreK_le_legendreEc hk
  rw [nakataParamFn_def]
  have hfac : 0 < 2 * TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k := by
    linarith
  positivity

/-- Derivative of `nakataParamFn` on `(0, 1)`:
`nakataParamFn' k = 4 E(k) (E(k) - (1 - k²) K(k)) / (k (1 - k²))`. -/
theorem hasDerivAt_nakataParamFn {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt nakataParamFn
      (4 * TauCeti.Real.legendreEc k *
        (TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) /
        (k * (1 - k ^ 2))) k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 1 - k ^ 2 ≠ 0 := by linarith
  have hK := TauCeti.Real.hasDerivAt_legendreK hk2
  have hE := TauCeti.Real.hasDerivAt_legendreEc hk2
  have hm := (hasDerivAt_pow 2 k).const_sub 1
  have hcomb := (hK.const_mul 2).mul ((hE.const_mul 2).sub (hm.mul hK))
  refine (hcomb.congr_of_eventuallyEq
    (.of_forall fun x ↦ (nakataParamFn_def x).symm)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hk0.ne', h1k]
  ring

/-- `nakataParamFn` is continuous on `[0, 1)`. -/
theorem continuousOn_nakataParamFn : ContinuousOn nakataParamFn (Set.Ico 0 1) := by
  have hsub : Ico (0 : ℝ) 1 ⊆ {k : ℝ | k ^ 2 < 1} := fun k hk ↦ by
    rw [mem_ofPred_eq]
    nlinarith [hk.1, hk.2]
  have hK : ContinuousOn TauCeti.Real.legendreK (Ico 0 1) :=
    TauCeti.Real.continuousOn_legendreK.mono hsub
  have hE : ContinuousOn TauCeti.Real.legendreEc (Ico 0 1) :=
    TauCeti.Real.continuous_legendreEc.continuousOn
  have hC : ContinuousOn
      (fun k ↦ 2 * TauCeti.Real.legendreK k *
        (2 * TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k))
      (Ico 0 1) :=
    (continuousOn_const.mul hK).mul
      ((continuousOn_const.mul hE).sub
        ((continuousOn_const.sub (continuousOn_pow 2)).mul hK))
  exact hC.congr fun k _ ↦ nakataParamFn_def k

/-- `nakataParamFn` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_nakataParamFn : StrictMonoOn nakataParamFn (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) continuousOn_nakataParamFn fun k hk ↦ ?_
  rw [interior_Ico] at hk
  rw [(hasDerivAt_nakataParamFn hk.1 hk.2).deriv]
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hE := TauCeti.Real.legendreEc_pos k
  have hlt := one_sub_sq_mul_legendreK_lt_legendreEc hk.1.ne' hk2
  have hnum : 0 < 4 * TauCeti.Real.legendreEc k *
      (TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) := by
    nlinarith
  have hden : 0 < k * (1 - k ^ 2) := mul_pos hk.1 (sub_pos.2 hk2)
  exact div_pos hnum hden

/-- `nakataParamFn k → +∞` as `k → 1⁻`. -/
theorem tendsto_nakataParamFn_nhdsLT_one :
    Filter.Tendsto nakataParamFn (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hE : Tendsto (fun k ↦ 2 * TauCeti.Real.legendreEc k) (𝓝[<] 1) (𝓝 2) := by
    have h := (TauCeti.Real.tendsto_legendreEc_nhds_one.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))).const_mul 2
    simpa using h
  have hfac : Tendsto
      (fun k ↦ 2 * TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k)
      (𝓝[<] 1) (𝓝 2) := by
    simpa using hE.sub TauCeti.Real.tendsto_one_sub_sq_mul_legendreK_nhdsLT_one
  have hge1 : ∀ᶠ k in 𝓝[<] 1,
      1 ≤ 2 * TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k :=
    hfac.eventually (eventually_ge_nhds (by norm_num))
  have hKnonneg : ∀ᶠ k in 𝓝[<] 1, 0 ≤ TauCeti.Real.legendreK k := by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
    exact (TauCeti.Real.legendreK_pos (by nlinarith [hk.1, hk.2])).le
  have htop : Tendsto (fun k ↦ 2 * TauCeti.Real.legendreK k) (𝓝[<] 1) atTop :=
    TauCeti.Real.tendsto_legendreK_nhdsLT_one.const_mul_atTop two_pos
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ htop
  filter_upwards [hge1, hKnonneg] with k hk1 hkK
  rw [nakataParamFn_def]
  calc
    2 * TauCeti.Real.legendreK k = 2 * TauCeti.Real.legendreK k * 1 := (mul_one _).symm
    _ ≤ 2 * TauCeti.Real.legendreK k *
        (2 * TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) :=
      mul_le_mul_of_nonneg_left hk1 (by linarith)

/-- For `r > π² / 2`, there is a unique `k ∈ (0, 1)` with `r = nakataParamFn k`. -/
theorem existsUnique_nakataParamFn_eq {r : ℝ} (hr : Real.pi ^ 2 / 2 < r) :
    ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧ r = nakataParamFn k := by
  have h0 : nakataParamFn 0 < r := by rwa [nakataParamFn_zero]
  obtain ⟨b, hrb, hb⟩ :=
    ((tendsto_nakataParamFn_nhdsLT_one.eventually_gt_atTop r).and
      (Ioo_mem_nhdsLT one_pos)).exists
  have hsub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun k hk ↦ ⟨hk.1, hk.2.trans_lt hb.2⟩
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    intermediate_value_Ioo hb.1.le (continuousOn_nakataParamFn.mono hsub) ⟨h0, hrb⟩
  refine ⟨k, ⟨⟨hk_mem.1, hk_mem.2.trans hb.2⟩, hk_eq.symm⟩, ?_⟩
  rintro k' ⟨hk', rfl⟩
  exact strictMonoOn_nakataParamFn.injOn ⟨hk'.1.le, hk'.2⟩
    ⟨hk_mem.1.le, hk_mem.2.trans hb.2⟩ hk_eq.symm

/-- For `r > 0`, the equation `r = nakataParamFn k` has a solution `k ∈ (0, 1)` if and only if
`r > π² / 2`. -/
theorem exists_nakataParamFn_eq_iff {r : ℝ} (hr : 0 < r) :
    (∃ k ∈ Set.Ioo (0 : ℝ) 1, r = nakataParamFn k) ↔ Real.pi ^ 2 / 2 < r := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← nakataParamFn_zero]
    exact strictMonoOn_nakataParamFn ⟨le_rfl, zero_lt_one⟩ ⟨hk.1.le, hk.2⟩ hk.1
  · intro hrpi
    obtain ⟨k, hk, -⟩ := existsUnique_nakataParamFn_eq hrpi
    exact ⟨k, hk.1, hk.2⟩

end Papers.arxiv_2207_13615
