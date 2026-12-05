/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projecting onto rectangular hyperbolic paraboloids in Hilbert space",
   arXiv:2206.04878, https://arxiv.org/abs/2206.04878, DOI:
   https://doi.org/10.23952/asvao.5.2023.2.04. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04878.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Root-Finding Equations and Scalar Minimization Analysis

This module establishes the calculus, monotonicity, root existence/uniqueness, scalar
two-variable minimization characterizations, and numerical root brackets for Bauschke, Lal, and
Wang (*Projecting onto rectangular hyperbolic paraboloids in Hilbert space*, `arXiv:2206.04878`,
Sections 3–4), proved under standard Lean axioms:

- **Quintic root-finding equation** (`quinticFun`): `hasDerivAt_quinticFun`,
  `quinticFun_strictAntiOn_Ioo`, and `existsUnique_root_quinticFun`.
- **Boundary cubic equations** (`cubicFun₁`, `cubicFun₂`): `cubicFun₁_neg_one`,
  `hasDerivAt_cubicFun₁`, `cubicFun₁_strictMonoOn_Iio`, `existsUnique_root_cubicFun₁_Ioo`,
  `existsUnique_root_cubicFun₁_Iio_neg_one`, `cubicFun₂_eq_cubicFun₁_neg`,
  `cubicFun₂_strictAntiOn_Ioi`, and `existsUnique_root_cubicFun₂_Ioo`.
- **Scalar minimization on $[0, \infty)^2$** (`scalarObj`): `scalarObj_swap` and the complete
  four-case characterizations `isMinOn_scalarObj_iff_case1`, `isMinOn_scalarObj_iff_case2a`,
  `isMinOn_scalarObj_iff_case2b`, `isMinOn_scalarObj_iff_case3a`,
  `isMinOn_scalarObj_iff_case3b`, `isMinOn_scalarObj_iff_case4a`,
  `isMinOn_scalarObj_iff_case4b`, `isMinOn_scalarObj_iff_case4c`.
- **Example 3.2 numerical root brackets**: `ex1_pt1_root_bounds` and `ex1_pt2_root_bounds`.

## Source correspondence

- `submitted.tex:1050,1163-1180`: quintic equation $g(\lambda) = 0$ and uniqueness on $(-1, 1)$.
- `submitted.tex:1069,1227-1375`: first boundary cubic $g_1(\lambda) = 0$ on $(-1, 1)$ and
  $(-\infty, -1)$.
- `submitted.tex:1096,1400-1441`: second boundary cubic $g_2(\lambda) = 0$ by reflection.
- `submitted.tex:1134-1593`: four-case optimization analysis for Theorem 3.1.
- `submitted.tex:1609-1647`: numerical root brackets for Example 3.2(1)–(2).
-/

public section

namespace Papers.arxiv_2206_04878

/-! ### Quintic Root-Finding Equation -/

/-- Derivative of `quinticFun α β p q γ₀` at `lam` for `|lam| < 1`. -/
theorem hasDerivAt_quinticFun (α β p q γ₀ : ℝ) {lam : ℝ} (hlam : |lam| < 1) :
    HasDerivAt (quinticFun α β p q γ₀)
      ((2 * (p * (lam ^ 3 + 3 * lam) - q * (1 + 3 * lam ^ 2))) / (1 - lam ^ 2) ^ 3 -
        2 * α ^ 2 / β ^ 2) lam := by
  have habs := abs_lt.mp hlam
  have hlam2 : lam ^ 2 < 1 := by nlinarith [habs.1, habs.2]
  have h1m : 1 - lam ^ 2 ≠ 0 := sub_ne_zero.mpr hlam2.ne'
  have hden : (1 - lam ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1m
  have hnum : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) * p - 2 * x * q) (2 * lam * p - 2 * q) lam :=
    (((((hasDerivAt_pow 2 lam).add_const 1).mul_const p).sub
      ((hasDerivAt_id lam).const_mul (2 * q))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)).congr_deriv (by ring)
  have hpow2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 2)
      (2 * (1 - lam ^ 2) ^ (2 - 1) * (-(2 * lam ^ (2 - 1)))) lam :=
    ((hasDerivAt_pow 2 lam).const_sub 1).pow 2
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x * α ^ 2 / β ^ 2) (2 * α ^ 2 / β ^ 2) lam := by
    simpa using (((hasDerivAt_id lam).const_mul 2).mul_const (α ^ 2)).div_const (β ^ 2)
  have hfun : quinticFun α β p q γ₀ = fun x ↦
      ((x ^ 2 + 1) * p - 2 * x * q) / (1 - x ^ 2) ^ 2 - 2 * x * α ^ 2 / β ^ 2 - 2 * α * γ₀ :=
    funext fun x ↦ quinticFun_def α β p q γ₀ x
  rw [hfun]
  refine (((hnum.div hpow2 hden).sub hlin).sub_const (2 * α * γ₀)).congr_deriv ?_
  have hq :
      ((2 * lam * p - 2 * q) * (1 - lam ^ 2) ^ 2 -
        ((lam ^ 2 + 1) * p - 2 * lam * q) *
          (2 * (1 - lam ^ 2) ^ (2 - 1) * -(2 * lam ^ (2 - 1)))) /
        ((1 - lam ^ 2) ^ 2) ^ 2 =
      (2 * (p * (lam ^ 3 + 3 * lam) - q * (1 + 3 * lam ^ 2))) / (1 - lam ^ 2) ^ 3 := by
    field_simp [h1m]; ring
  simp only [hq]

/-- `quinticFun α β p q γ₀` is strictly antitone on `(-1, 1)` when `α ≠ 0`, `0 < β`, and
`-q < p < q`. -/
theorem quinticFun_strictAntiOn_Ioo (α β p q γ₀ : ℝ) (hα : α ≠ 0) (hβ : 0 < β)
    (hpq₁ : -q < p) (hpq₂ : p < q) :
    StrictAntiOn (quinticFun α β p q γ₀) (Set.Ioo (-1) 1) := by
  let f' : ℝ → ℝ := fun x ↦
    (2 * (p * (x ^ 3 + 3 * x) - q * (1 + 3 * x ^ 2))) / (1 - x ^ 2) ^ 3 - 2 * α ^ 2 / β ^ 2
  have hcont : ContinuousOn (quinticFun α β p q γ₀) (Set.Ioo (-1) 1) := fun x hx ↦
    (hasDerivAt_quinticFun α β p q γ₀ (abs_lt.mpr hx)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo (-1) 1) (f' := f') hcont ?_ ?_
  · intro x hx
    exact (hasDerivAt_quinticFun α β p q γ₀ (abs_lt.mpr (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    have hmem : x ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset hx
    have h1px : 0 < 1 + x := by linarith [hmem.1]
    have h1mx : 0 < 1 - x := by linarith [hmem.2]
    have hden : 0 < (1 - x ^ 2) ^ 3 := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; positivity
    have hnum_neg : p * (x ^ 3 + 3 * x) - q * (1 + 3 * x ^ 2) < 0 := by
      have hid : 2 * (p * (x ^ 3 + 3 * x) - q * (1 + 3 * x ^ 2)) =
          (p + q) * (x - 1) ^ 3 - (q - p) * (x + 1) ^ 3 := by ring
      have hpq_pos : 0 < p + q := by linarith
      have hqp_pos : 0 < q - p := by linarith
      have hsq1 : 0 < (x - 1) ^ 2 := sq_pos_of_neg (by linarith [hmem.2])
      have hx1_neg : (x - 1) ^ 3 < 0 := by nlinarith [hmem.2]
      have hx2_pos : 0 < (x + 1) ^ 3 := by nlinarith [h1px]
      nlinarith
    have h1 : 2 * (p * (x ^ 3 + 3 * x) - q * (1 + 3 * x ^ 2)) / (1 - x ^ 2) ^ 3 < 0 :=
      div_neg_of_neg_of_pos (by linarith) hden
    have h2 : 0 < 2 * α ^ 2 / β ^ 2 := by positivity
    dsimp [f']; linarith

private lemma min_half_sqrt_sq_le {c : ℝ} (hc : 0 ≤ c) :
    (min (1 / 2 : ℝ) (Real.sqrt c)) ^ 2 ≤ c := by
  have h1 : 0 ≤ min (1 / 2 : ℝ) (Real.sqrt c) := by positivity
  have h2 := min_le_right (1 / 2 : ℝ) (Real.sqrt c)
  nlinarith [Real.mul_self_sqrt hc]

/-- For `α ≠ 0`, `0 < β`, and `-q < p < q`, `quinticFun α β p q γ₀` has a unique root in
`(-1, 1)`. -/
theorem existsUnique_root_quinticFun (α β p q γ₀ : ℝ) (hα : α ≠ 0) (hβ : 0 < β)
    (hpq₁ : -q < p) (hpq₂ : p < q) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1, quinticFun α β p q γ₀ lam = 0 := by
  have hanti := quinticFun_strictAntiOn_Ioo α β p q γ₀ hα hβ hpq₁ hpq₂
  have hpq_pos : 0 < p + q := by linarith
  have hqp_pos : 0 < q - p := by linarith
  have hdecomp : ∀ x : ℝ, |x| < 1 → quinticFun α β p q γ₀ x =
      (p + q) / (2 * (1 + x) ^ 2) - (q - p) / (2 * (1 - x) ^ 2) -
        2 * x * α ^ 2 / β ^ 2 - 2 * α * γ₀ := by
    intro x hx
    have hxp : 1 + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
    have hxm : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    have h1m : 1 - x ^ 2 ≠ 0 := by rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; positivity
    rw [quinticFun_def]; field_simp [h1m, hxp, hxm]; ring
  let M : ℝ := (q - p) / 2 + 2 * α ^ 2 / β ^ 2 + |2 * α * γ₀| + 1
  have hM_pos : 0 < M := by positivity
  let eps₁ : ℝ := min (1 / 2 : ℝ) (Real.sqrt ((p + q) / (2 * M)))
  have heps₁_pos : 0 < eps₁ := by positivity
  have heps₁_half : eps₁ ≤ 1 / 2 := min_le_left _ _
  have heps₁_sq : eps₁ ^ 2 ≤ (p + q) / (2 * M) := min_half_sqrt_sq_le (by positivity)
  let lam₁ : ℝ := -1 + eps₁
  have hlam₁_mem : lam₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlam₁_pos : 0 < quinticFun α β p q γ₀ lam₁ := by
    rw [hdecomp lam₁ (abs_lt.mpr hlam₁_mem)]
    have hterm1 : M ≤ (p + q) / (2 * (1 + lam₁) ^ 2) := by
      rw [show 1 + lam₁ = eps₁ by ring, le_div_iff₀ (by positivity)]
      have hmul : (2 * M) * eps₁ ^ 2 ≤ (2 * M) * ((p + q) / (2 * M)) := by gcongr
      rwa [mul_div_cancel₀ _ (by positivity), show (2 * M) * eps₁ ^ 2 = M * (2 * eps₁ ^ 2) by ring]
        at hmul
    have hterm2 : (q - p) / (2 * (1 - lam₁) ^ 2) ≤ (q - p) / 2 := by
      have : 1 ≤ 1 - lam₁ := by linarith
      gcongr; nlinarith
    have hterm3 : 2 * lam₁ * α ^ 2 / β ^ 2 ≤ 2 * α ^ 2 / β ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [hlam₁_mem.2, sq_nonneg α]) (by positivity)
    linarith [le_abs_self (2 * α * γ₀), show M = (q - p) / 2 + 2 * α ^ 2 / β ^ 2 + |2 * α * γ₀| + 1
      from rfl]
  let N : ℝ := (p + q) / 2 + 2 * α ^ 2 / β ^ 2 + |2 * α * γ₀| + 1
  have hN_pos : 0 < N := by positivity
  let eps₂ : ℝ := min (1 / 2 : ℝ) (Real.sqrt ((q - p) / (2 * N)))
  have heps₂_pos : 0 < eps₂ := by positivity
  have heps₂_half : eps₂ ≤ 1 / 2 := min_le_left _ _
  have heps₂_sq : eps₂ ^ 2 ≤ (q - p) / (2 * N) := min_half_sqrt_sq_le (by positivity)
  let lam₂ : ℝ := 1 - eps₂
  have hlam₂_mem : lam₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlam₂_neg : quinticFun α β p q γ₀ lam₂ < 0 := by
    rw [hdecomp lam₂ (abs_lt.mpr hlam₂_mem)]
    have hterm1 : (p + q) / (2 * (1 + lam₂) ^ 2) ≤ (p + q) / 2 := by
      have : 1 ≤ 1 + lam₂ := by linarith
      gcongr; nlinarith
    have hterm2 : N ≤ (q - p) / (2 * (1 - lam₂) ^ 2) := by
      rw [show 1 - lam₂ = eps₂ by ring, le_div_iff₀ (by positivity)]
      have hmul : (2 * N) * eps₂ ^ 2 ≤ (2 * N) * ((q - p) / (2 * N)) := by gcongr
      rwa [mul_div_cancel₀ _ (by positivity), show (2 * N) * eps₂ ^ 2 = N * (2 * eps₂ ^ 2) by ring]
        at hmul
    have hterm3 : -(2 * lam₂ * α ^ 2 / β ^ 2) ≤ 2 * α ^ 2 / β ^ 2 := by
      have hmul : -(2 * lam₂ * α ^ 2) ≤ 2 * α ^ 2 := by nlinarith [hlam₂_mem.1, sq_nonneg α]
      simpa [neg_div] using div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ β ^ 2)
    linarith [neg_le_abs (2 * α * γ₀), show N = (p + q) / 2 + 2 * α ^ 2 / β ^ 2 + |2 * α * γ₀| + 1
      from rfl]
  have hIcc_sub : Set.Icc lam₁ lam₂ ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨lt_of_lt_of_le hlam₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hlam₂_mem.2⟩
  have hcont : ContinuousOn (quinticFun α β p q γ₀) (Set.Icc lam₁ lam₂) := fun x hx ↦
    (hasDerivAt_quinticFun α β p q γ₀ (abs_lt.mpr (hIcc_sub hx))).continuousAt.continuousWithinAt
  obtain ⟨lam, hlam_Icc, hroot⟩ :=
    intermediate_value_Icc' (by linarith : lam₁ ≤ lam₂) hcont ⟨hlam₂_neg.le, hlam₁_pos.le⟩
  exact ⟨lam, ⟨hIcc_sub hlam_Icc, hroot⟩, fun mu ⟨hmu_mem, hmu_root⟩ ↦
    hanti.injOn hmu_mem (hIcc_sub hlam_Icc) (hmu_root.trans hroot.symm)⟩

/-! ### Boundary Cubic Equations -/

/-- Value of `cubicFun₁ α β n γ₀` at `lam = -1`. -/
theorem cubicFun₁_neg_one (α β n γ₀ : ℝ) :
    cubicFun₁ α β n γ₀ (-1) = n / 4 + 2 * α * (γ₀ - α / β ^ 2) := by
  rw [cubicFun₁_def]; ring

/-- Derivative of `cubicFun₁ α β n γ₀` at `lam` for `lam ≠ 1`. -/
theorem hasDerivAt_cubicFun₁ (α β n γ₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    HasDerivAt (cubicFun₁ α β n γ₀) (2 * n / (1 - lam) ^ 3 + 2 * α ^ 2 / β ^ 2) lam := by
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2)
      (2 * (1 - lam) ^ (2 - 1) * (-1)) lam := ((hasDerivAt_id lam).const_sub 1).pow 2
  have hinv := (hasDerivAt_const lam n).div hpow (pow_ne_zero 2 h1m)
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x * α ^ 2 / β ^ 2) (2 * α ^ 2 / β ^ 2) lam := by
    simpa using (((hasDerivAt_id lam).const_mul 2).mul_const (α ^ 2)).div_const (β ^ 2)
  have hfun : cubicFun₁ α β n γ₀ =
      fun x ↦ n / (1 - x) ^ 2 + 2 * x * α ^ 2 / β ^ 2 + 2 * α * γ₀ :=
    funext fun x ↦ cubicFun₁_def α β n γ₀ x
  rw [hfun]
  refine ((hinv.add hlin).add_const (2 * α * γ₀)).congr_deriv ?_
  have hq : (0 * (1 - lam) ^ 2 - n * (2 * (1 - lam) ^ (2 - 1) * -1)) / ((1 - lam) ^ 2) ^ 2 =
      2 * n / (1 - lam) ^ 3 := by field_simp [h1m]; ring
  simp only [hq]

/-- `cubicFun₁ α β n γ₀` is strictly monotone on `(-∞, 1)` when `α ≠ 0`, `0 < β`, and
`0 ≤ n`. -/
theorem cubicFun₁_strictMonoOn_Iio (α β n γ₀ : ℝ) (hα : α ≠ 0) (hβ : 0 < β) (hn : 0 ≤ n) :
    StrictMonoOn (cubicFun₁ α β n γ₀) (Set.Iio 1) := by
  let f' : ℝ → ℝ := fun x ↦ 2 * n / (1 - x) ^ 3 + 2 * α ^ 2 / β ^ 2
  have hcont : ContinuousOn (cubicFun₁ α β n γ₀) (Set.Iio 1) :=
    fun x hx ↦ (hasDerivAt_cubicFun₁ α β n γ₀ (ne_of_lt hx)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iio 1) (f' := f') hcont ?_ ?_
  · intro x hx; exact (hasDerivAt_cubicFun₁ α β n γ₀ (interior_subset hx).ne).hasDerivWithinAt
  · intro x hx
    have h1m : 0 < 1 - x := sub_pos.mpr (interior_subset hx)
    have h1 : 0 ≤ 2 * n / (1 - x) ^ 3 := by positivity
    have h2 : 0 < 2 * α ^ 2 / β ^ 2 := by positivity
    dsimp [f']; linarith

/-- For `α ≠ 0`, `0 < β`, `0 < n`, and `α * (γ₀ - α / β ^ 2) < -n / 8`, `cubicFun₁ α β n γ₀`
has a unique root in `(-1, 1)`. -/
theorem existsUnique_root_cubicFun₁_Ioo (α β n γ₀ : ℝ) (hα : α ≠ 0) (hβ : 0 < β) (hn : 0 < n)
    (hcond : α * (γ₀ - α / β ^ 2) < -n / 8) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1, cubicFun₁ α β n γ₀ lam = 0 := by
  have hmono := cubicFun₁_strictMonoOn_Iio α β n γ₀ hα hβ hn.le
  have hneg1 : cubicFun₁ α β n γ₀ (-1) < 0 := by rw [cubicFun₁_neg_one]; linarith
  let M : ℝ := 2 * α ^ 2 / β ^ 2 + |2 * α * γ₀| + 1
  have hM_pos : 0 < M := by positivity
  let eps : ℝ := min (1 / 2 : ℝ) (Real.sqrt (n / M))
  have heps_pos : 0 < eps := by positivity
  have heps_half : eps ≤ 1 / 2 := min_le_left _ _
  have heps_sq : eps ^ 2 ≤ n / M := min_half_sqrt_sq_le (by positivity)
  let lam₂ : ℝ := 1 - eps
  have hlam₂_mem : lam₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlam₂_pos : 0 < cubicFun₁ α β n γ₀ lam₂ := by
    rw [cubicFun₁_def]
    have hterm1 : M ≤ n / (1 - lam₂) ^ 2 := by
      rw [show 1 - lam₂ = eps by ring, le_div_iff₀ (by positivity)]
      have hmul : M * eps ^ 2 ≤ M * (n / M) := by gcongr
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hmul
    have hterm2 : -(2 * α ^ 2 / β ^ 2) ≤ 2 * lam₂ * α ^ 2 / β ^ 2 := by
      have hmul : -2 * α ^ 2 ≤ 2 * lam₂ * α ^ 2 := by nlinarith [hlam₂_mem.1, sq_nonneg α]
      simpa [neg_div] using div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ β ^ 2)
    linarith [neg_abs_le (2 * α * γ₀), show M = 2 * α ^ 2 / β ^ 2 + |2 * α * γ₀| + 1 from rfl]
  have hIcc_sub : Set.Icc (-1 : ℝ) lam₂ ⊆ Set.Iio (1 : ℝ) :=
    fun x hx ↦ lt_of_le_of_lt hx.2 hlam₂_mem.2
  have hcont : ContinuousOn (cubicFun₁ α β n γ₀) (Set.Icc (-1) lam₂) :=
    fun x hx ↦ (hasDerivAt_cubicFun₁ α β n γ₀ (hIcc_sub hx).ne).continuousAt.continuousWithinAt
  obtain ⟨lam, hlam_Icc, hroot⟩ :=
    intermediate_value_Icc hlam₂_mem.1.le hcont ⟨hneg1.le, hlam₂_pos.le⟩
  have hlam_ne1 : lam ≠ -1 := fun h ↦ by rw [h] at hroot; linarith
  have hlam_Ioo : lam ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hlam_Icc.1 hlam_ne1.symm, lt_of_le_of_lt hlam_Icc.2 hlam₂_mem.2⟩
  exact ⟨lam, ⟨hlam_Ioo, hroot⟩, fun mu ⟨hmu_mem, hmu_root⟩ ↦
    hmono.injOn hmu_mem.2 hlam_Ioo.2 (hmu_root.trans hroot.symm)⟩

/-- For `α ≠ 0`, `0 < β`, `0 < n`, and `-n / 8 < α * (γ₀ - α / β ^ 2)`, `cubicFun₁ α β n γ₀`
has a unique root in `(-∞, -1)`. -/
theorem existsUnique_root_cubicFun₁_Iio_neg_one (α β n γ₀ : ℝ) (hα : α ≠ 0) (hβ : 0 < β)
    (hn : 0 < n) (hcond : -n / 8 < α * (γ₀ - α / β ^ 2)) :
    ∃! lam ∈ Set.Iio (-1 : ℝ), cubicFun₁ α β n γ₀ lam = 0 := by
  have hmono := cubicFun₁_strictMonoOn_Iio α β n γ₀ hα hβ hn.le
  have hneg1 : 0 < cubicFun₁ α β n γ₀ (-1) := by rw [cubicFun₁_neg_one]; linarith
  let C : ℝ := n / 4 + |2 * α * γ₀| + 1
  let c : ℝ := 2 * α ^ 2 / β ^ 2
  have hc_pos : 0 < c := by positivity
  let lam₁ : ℝ := min (-2 : ℝ) (-C / c)
  have hlam₁_lt : lam₁ < -1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam₁_neg : cubicFun₁ α β n γ₀ lam₁ < 0 := by
    rw [cubicFun₁_def]
    have h1m : 2 ≤ 1 - lam₁ := by linarith [min_le_left (-2 : ℝ) (-C / c)]
    have hterm1 : n / (1 - lam₁) ^ 2 ≤ n / 4 := by gcongr; nlinarith
    have hterm2 : 2 * lam₁ * α ^ 2 / β ^ 2 ≤ -C := by
      have hmul : lam₁ * c ≤ (-C / c) * c :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hc_pos.le
      rw [div_mul_cancel₀ _ hc_pos.ne'] at hmul
      rwa [show 2 * lam₁ * α ^ 2 / β ^ 2 = lam₁ * c by dsimp [c]; ring]
    linarith [le_abs_self (2 * α * γ₀), show C = n / 4 + |2 * α * γ₀| + 1 from rfl]
  have hIcc_sub : Set.Icc lam₁ (-1 : ℝ) ⊆ Set.Iio (1 : ℝ) :=
    fun x hx ↦ lt_of_le_of_lt hx.2 (by norm_num)
  have hcont : ContinuousOn (cubicFun₁ α β n γ₀) (Set.Icc lam₁ (-1)) :=
    fun x hx ↦ (hasDerivAt_cubicFun₁ α β n γ₀ (hIcc_sub hx).ne).continuousAt.continuousWithinAt
  obtain ⟨lam, hlam_Icc, hroot⟩ :=
    intermediate_value_Icc hlam₁_lt.le hcont ⟨hlam₁_neg.le, hneg1.le⟩
  have hlam_Iio : lam ∈ Set.Iio (-1 : ℝ) :=
    lt_of_le_of_ne hlam_Icc.2 fun h ↦ by rw [h] at hroot; linarith
  exact ⟨lam, ⟨hlam_Iio, hroot⟩, fun mu ⟨hmu_mem, hmu_root⟩ ↦
    hmono.injOn (lt_trans hmu_mem (by norm_num : (-1 : ℝ) < 1))
      (lt_trans hlam_Iio (by norm_num : (-1 : ℝ) < 1)) (hmu_root.trans hroot.symm)⟩

/-! ### Second Boundary Cubic Equation -/

/-- Reflection symmetry `cubicFun₂ α β n γ₀ lam = cubicFun₁ (-α) β n γ₀ (-lam)`. -/
theorem cubicFun₂_eq_cubicFun₁_neg (α β n γ₀ lam : ℝ) :
    cubicFun₂ α β n γ₀ lam = cubicFun₁ (-α) β n γ₀ (-lam) := by
  rw [cubicFun₂_def, cubicFun₁_def]; ring

/-- `cubicFun₂ α β n γ₀` is strictly antitone on `(-1, ∞)` when `α ≠ 0`, `0 < β`, and
`0 ≤ n`. -/
theorem cubicFun₂_strictAntiOn_Ioi (α β n γ₀ : ℝ) (hα : α ≠ 0) (hβ : 0 < β) (hn : 0 ≤ n) :
    StrictAntiOn (cubicFun₂ α β n γ₀) (Set.Ioi (-1)) := by
  have hmono := cubicFun₁_strictMonoOn_Iio (-α) β n γ₀ (neg_ne_zero.mpr hα) hβ hn
  intro x hx y hy hxy
  rw [cubicFun₂_eq_cubicFun₁_neg, cubicFun₂_eq_cubicFun₁_neg]
  have hx' : (-1 : ℝ) < x := hx
  have hy' : (-1 : ℝ) < y := hy
  exact hmono (by linarith : -y < 1) (by linarith : -x < 1) (neg_lt_neg hxy)

/-- For `α ≠ 0`, `0 < β`, `0 < n`, and `n / 8 < α * (γ₀ + α / β ^ 2)`, `cubicFun₂ α β n γ₀`
has a unique root in `(-1, 1)`. -/
theorem existsUnique_root_cubicFun₂_Ioo (α β n γ₀ : ℝ) (hα : α ≠ 0) (hβ : 0 < β) (hn : 0 < n)
    (hcond : n / 8 < α * (γ₀ + α / β ^ 2)) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1, cubicFun₂ α β n γ₀ lam = 0 := by
  have hcond' : (-α) * (γ₀ - (-α) / β ^ 2) < -n / 8 := by
    have : (-α) * (γ₀ - (-α) / β ^ 2) = -(α * (γ₀ + α / β ^ 2)) := by ring
    linarith
  obtain ⟨mu, ⟨hmu_mem, hmu_root⟩, hmu_uniq⟩ :=
    existsUnique_root_cubicFun₁_Ioo (-α) β n γ₀ (neg_ne_zero.mpr hα) hβ hn hcond'
  refine ⟨-mu, ⟨⟨by linarith [hmu_mem.2], by linarith [hmu_mem.1]⟩, ?_⟩, ?_⟩
  · rw [cubicFun₂_eq_cubicFun₁_neg, neg_neg]; exact hmu_root
  · intro lam ⟨hlam_mem, hlam_root⟩
    have hneg : -lam = mu := by
      refine hmu_uniq (-lam) ⟨⟨by linarith [hlam_mem.2], by linarith [hlam_mem.1]⟩, ?_⟩
      rwa [← cubicFun₂_eq_cubicFun₁_neg]
    linarith

/-! ### Scalar Objective Minimization Analysis on `[0, ∞) × [0, ∞)` -/

/-- Symmetry of `scalarObj` under swapping `a, b` and `a₀, b₀` while negating `α`. -/
theorem scalarObj_swap (α β a₀ b₀ γ₀ a b : ℝ) :
    scalarObj α β a₀ b₀ γ₀ a b = scalarObj (-α) β b₀ a₀ γ₀ b a := by
  rw [scalarObj_def, scalarObj_def]; ring

private lemma scalarObj_sub_eq_of_kkt {α β a₀ b₀ γ₀ lam as bs a b : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (ha : (1 + lam) * as = a₀) (hb : (1 - lam) * bs = b₀)
    (hγ : (as ^ 2 - bs ^ 2) / (2 * α) - γ₀ = lam * α / β ^ 2) :
    scalarObj α β a₀ b₀ γ₀ a b - scalarObj α β a₀ b₀ γ₀ as bs =
      (1 + lam) * (a - as) ^ 2 + (1 - lam) * (b - bs) ^ 2 +
        β ^ 2 * ((a ^ 2 - b ^ 2) / (2 * α) - (as ^ 2 - bs ^ 2) / (2 * α)) ^ 2 := by
  have hγ₀ : γ₀ = (as ^ 2 - bs ^ 2) / (2 * α) - lam * α / β ^ 2 := by linarith
  rw [scalarObj_def, scalarObj_def, ← ha, ← hb, hγ₀]; field_simp [hα, hβ]; ring

private lemma isMinOn_scalarObj_of_kkt {α β a₀ b₀ γ₀ lam as bs : ℝ}
    (hα : α ≠ 0) (hβ : 0 < β) (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (has : 0 ≤ as) (hbs : 0 ≤ bs)
    (ha : (1 + lam) * as = a₀) (hb : (1 - lam) * bs = b₀)
    (hγ : (as ^ 2 - bs ^ 2) / (2 * α) - γ₀ = lam * α / β ^ 2) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β a₀ b₀ γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      x = (as, bs) := by
  have h1p : 0 < 1 + lam := by linarith [hlam.1]
  have h1m : 0 < 1 - lam := by linarith [hlam.2]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : scalarObj α β a₀ b₀ γ₀ x.1 x.2 ≤ scalarObj α β a₀ b₀ γ₀ as bs :=
      hmin (Set.mk_mem_prod has hbs)
    have hsub := scalarObj_sub_eq_of_kkt hα hβ.ne' ha hb hγ (a := x.1) (b := x.2)
    have hnn1 : 0 ≤ (1 + lam) * (x.1 - as) ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 - lam) * (x.2 - bs) ^ 2 := by positivity
    have hnn3 : 0 ≤ β ^ 2 * ((x.1 ^ 2 - x.2 ^ 2) / (2 * α) -
        (as ^ 2 - bs ^ 2) / (2 * α)) ^ 2 := by positivity
    have hz1 : (1 + lam) * (x.1 - as) ^ 2 = 0 := by linarith
    have hz2 : (1 - lam) * (x.2 - bs) ^ 2 = 0 := by linarith
    exact Prod.ext
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left h1p.ne')))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left h1m.ne')))
  · rintro rfl
    refine ⟨Set.mk_mem_prod has hbs, fun y _ ↦ ?_⟩
    change scalarObj α β a₀ b₀ γ₀ as bs ≤ scalarObj α β a₀ b₀ γ₀ y.1 y.2
    have hsub := scalarObj_sub_eq_of_kkt hα hβ.ne' ha hb hγ (a := y.1) (b := y.2)
    have hpos : 0 ≤ (1 + lam) * (y.1 - as) ^ 2 + (1 - lam) * (y.2 - bs) ^ 2 +
        β ^ 2 * ((y.1 ^ 2 - y.2 ^ 2) / (2 * α) - (as ^ 2 - bs ^ 2) / (2 * α)) ^ 2 := by
      positivity
    linarith

private lemma scalarObj_case2b_eq {α β b₀ γ₀ a b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    scalarObj α β 0 b₀ γ₀ a b =
      2 * (b - b₀ / 2) ^ 2 + β ^ 2 * ((a ^ 2 - b ^ 2) / (2 * α) - (γ₀ - α / β ^ 2)) ^ 2 +
        (2 * α * γ₀ - α ^ 2 / β ^ 2 + b₀ ^ 2 / 2) := by
  rw [scalarObj_def]; field_simp [hα, hβ]; ring

private lemma isMinOn_scalarObj_case2b_gen {α β b₀ γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hb₀ : 0 ≤ b₀) (hcond : -b₀ ^ 2 / 8 ≤ α * (γ₀ - α / β ^ 2)) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 b₀ γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      0 ≤ x.1 ∧ x.2 = b₀ / 2 ∧ x.1 ^ 2 = 2 * α * (γ₀ - α / β ^ 2) + b₀ ^ 2 / 4 := by
  let r : ℝ := 2 * α * (γ₀ - α / β ^ 2) + b₀ ^ 2 / 4
  have hr : 0 ≤ r := by
    dsimp [r]; linarith [show 2 * α * (γ₀ - α / β ^ 2) = 2 * (α * (γ₀ - α / β ^ 2)) by ring]
  have hw_val : scalarObj α β 0 b₀ γ₀ (Real.sqrt r) (b₀ / 2) =
      2 * α * γ₀ - α ^ 2 / β ^ 2 + b₀ ^ 2 / 2 := by
    rw [scalarObj_case2b_eq hα hβ.ne']
    have h2 : (Real.sqrt r ^ 2 - (b₀ / 2) ^ 2) / (2 * α) - (γ₀ - α / β ^ 2) = 0 := by
      rw [Real.sq_sqrt hr]; dsimp [r]; field_simp [hα, hβ.ne']; ring
    rw [show b₀ / 2 - b₀ / 2 = 0 by ring, h2]; ring
  constructor
  · rintro ⟨hx, hmin⟩
    have hle : scalarObj α β 0 b₀ γ₀ x.1 x.2 ≤ 2 * α * γ₀ - α ^ 2 / β ^ 2 + b₀ ^ 2 / 2 :=
      hw_val ▸ hmin (Set.mk_mem_prod (Real.sqrt_nonneg r) (Set.mem_Ici.mpr (by linarith)))
    rw [scalarObj_case2b_eq hα hβ.ne'] at hle
    have hnn1 : 0 ≤ 2 * (x.2 - b₀ / 2) ^ 2 := by positivity
    have hnn2 : 0 ≤ β ^ 2 * ((x.1 ^ 2 - x.2 ^ 2) / (2 * α) - (γ₀ - α / β ^ 2)) ^ 2 := by
      positivity
    have hx2 : x.2 = b₀ / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hz2 : β ^ 2 * ((x.1 ^ 2 - x.2 ^ 2) / (2 * α) - (γ₀ - α / β ^ 2)) ^ 2 = 0 := by linarith
    have hdiff : (x.1 ^ 2 - x.2 ^ 2) / (2 * α) - (γ₀ - α / β ^ 2) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by positivity))
    have hx1sq : x.1 ^ 2 = 2 * α * (γ₀ - α / β ^ 2) + b₀ ^ 2 / 4 := by
      rw [hx2] at hdiff
      have hsub : x.1 ^ 2 - (2 * α * (γ₀ - α / β ^ 2) + b₀ ^ 2 / 4) =
          ((x.1 ^ 2 - (b₀ / 2) ^ 2) / (2 * α) - (γ₀ - α / β ^ 2)) * (2 * α) := by
        field_simp [hα, hβ.ne']; ring
      rw [hdiff, zero_mul] at hsub; linarith
    exact ⟨hx.1, hx2, hx1sq⟩
  · rintro ⟨hx1, hx2, hx1sq⟩
    refine ⟨Set.mk_mem_prod hx1 (Set.mem_Ici.mpr (by linarith)), fun y _ ↦ ?_⟩
    change scalarObj α β 0 b₀ γ₀ x.1 x.2 ≤ scalarObj α β 0 b₀ γ₀ y.1 y.2
    have hxval : scalarObj α β 0 b₀ γ₀ x.1 x.2 = 2 * α * γ₀ - α ^ 2 / β ^ 2 + b₀ ^ 2 / 2 := by
      rw [scalarObj_case2b_eq hα hβ.ne', hx2, hx1sq]
      have h2 : (2 * α * (γ₀ - α / β ^ 2) + b₀ ^ 2 / 4 - (b₀ / 2) ^ 2) / (2 * α) -
          (γ₀ - α / β ^ 2) = 0 := by field_simp [hα]; ring
      rw [show b₀ / 2 - b₀ / 2 = 0 by ring, h2]; ring
    rw [hxval, scalarObj_case2b_eq hα hβ.ne']
    have hnn : 0 ≤ 2 * (y.2 - b₀ / 2) ^ 2 +
        β ^ 2 * ((y.1 ^ 2 - y.2 ^ 2) / (2 * α) - (γ₀ - α / β ^ 2)) ^ 2 := by positivity
    linarith

private lemma isMinOn_scalarObj_swap_iff (α β a₀ b₀ γ₀ : ℝ) (x : ℝ × ℝ) :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β a₀ b₀ γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      ((x.2, x.1) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
        IsMinOn (fun p : ℝ × ℝ ↦ scalarObj (-α) β b₀ a₀ γ₀ p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (x.2, x.1)) :=
  ⟨fun ⟨hx, hmin⟩ ↦ ⟨Set.mk_mem_prod hx.2 hx.1, fun p hp ↦ by
      have h := hmin (Set.mk_mem_prod hp.2 hp.1)
      change scalarObj α β a₀ b₀ γ₀ x.1 x.2 ≤ scalarObj α β a₀ b₀ γ₀ p.2 p.1 at h
      change scalarObj (-α) β b₀ a₀ γ₀ x.2 x.1 ≤ scalarObj (-α) β b₀ a₀ γ₀ p.1 p.2
      rwa [scalarObj_swap α, scalarObj_swap α] at h⟩,
   fun ⟨hx, hmin⟩ ↦ ⟨Set.mk_mem_prod hx.2 hx.1, fun p hp ↦ by
      have h := hmin (Set.mk_mem_prod hp.2 hp.1)
      change scalarObj (-α) β b₀ a₀ γ₀ x.2 x.1 ≤ scalarObj (-α) β b₀ a₀ γ₀ p.2 p.1 at h
      change scalarObj α β a₀ b₀ γ₀ x.1 x.2 ≤ scalarObj α β a₀ b₀ γ₀ p.1 p.2
      rw [scalarObj_swap (-α), scalarObj_swap (-α), neg_neg] at h; exact h⟩⟩

private lemma scalarObj_case4b_eq {α β γ₀ a b : ℝ} (hα : α ≠ 0) :
    scalarObj α β 0 0 γ₀ a b =
      (1 - β ^ 2 * γ₀ / α) * a ^ 2 + (1 + β ^ 2 * γ₀ / α) * b ^ 2 +
        β ^ 2 * (a ^ 2 - b ^ 2) ^ 2 / (4 * α ^ 2) + β ^ 2 * γ₀ ^ 2 := by
  rw [scalarObj_def]; field_simp [hα]; ring

/-- Case (i) of scalar minimization: when `0 < a₀` and `0 < b₀`, the unique minimizer of
`scalarObj α β a₀ b₀ γ₀` on `[0, ∞)^2` is `(a₀ / (1 + lam), b₀ / (1 - lam))` where
`lam ∈ (-1, 1)` is the unique root of `quinticFun α β (a₀^2 - b₀^2) (a₀^2 + b₀^2) γ₀`. -/
theorem isMinOn_scalarObj_iff_case1 {α β a₀ b₀ γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β a₀ b₀ γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      ∃ lam ∈ Set.Ioo (-1 : ℝ) 1,
        quinticFun α β (a₀ ^ 2 - b₀ ^ 2) (a₀ ^ 2 + b₀ ^ 2) γ₀ lam = 0 ∧
          x = (a₀ / (1 + lam), b₀ / (1 - lam)) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, _⟩ := existsUnique_root_quinticFun α β
    (a₀ ^ 2 - b₀ ^ 2) (a₀ ^ 2 + b₀ ^ 2) γ₀ hα hβ (by nlinarith) (by nlinarith)
  have hiff : ∀ mu ∈ Set.Ioo (-1 : ℝ) 1,
      quinticFun α β (a₀ ^ 2 - b₀ ^ 2) (a₀ ^ 2 + b₀ ^ 2) γ₀ mu = 0 →
      ((x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
        IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β a₀ b₀ γ₀ p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
        x = (a₀ / (1 + mu), b₀ / (1 - mu))) := by
    intro mu hmu hmu_root
    have h1p : 0 < 1 + mu := by linarith [hmu.1]
    have h1m : 0 < 1 - mu := by linarith [hmu.2]
    have h1pm : 1 - mu ^ 2 ≠ 0 := by rw [show 1 - mu ^ 2 = (1 - mu) * (1 + mu) by ring]; positivity
    have hγ : ((a₀ / (1 + mu)) ^ 2 - (b₀ / (1 - mu)) ^ 2) / (2 * α) - γ₀ = mu * α / β ^ 2 := by
      rw [quinticFun_def] at hmu_root
      rw [show ((mu ^ 2 + 1) * (a₀ ^ 2 - b₀ ^ 2) - 2 * mu * (a₀ ^ 2 + b₀ ^ 2)) /
          (1 - mu ^ 2) ^ 2 = a₀ ^ 2 / (1 + mu) ^ 2 - b₀ ^ 2 / (1 - mu) ^ 2 by
        field_simp [h1p.ne', h1m.ne', h1pm]; ring] at hmu_root
      have hsq : (a₀ / (1 + mu)) ^ 2 - (b₀ / (1 - mu)) ^ 2 =
          2 * mu * α ^ 2 / β ^ 2 + 2 * α * γ₀ := by rw [div_pow, div_pow]; linarith
      rw [hsq]; field_simp [hα, hβ.ne']; ring
    exact isMinOn_scalarObj_of_kkt hα hβ hmu (div_nonneg ha₀.le h1p.le)
      (div_nonneg hb₀.le h1m.le) (mul_div_cancel₀ a₀ h1p.ne') (mul_div_cancel₀ b₀ h1m.ne') hγ
  exact ⟨fun h ↦ ⟨lam, hlam, hroot, (hiff lam hlam hroot).mp h⟩,
    fun ⟨mu, hmu, hmu_root, hx⟩ ↦ (hiff mu hmu hmu_root).mpr hx⟩

/-- Case (ii)(a) of scalar minimization: when `a₀ = 0`, `0 < b₀`, and
`α * (γ₀ - α / β ^ 2) < -b₀ ^ 2 / 8`, the unique minimizer of `scalarObj α β 0 b₀ γ₀` on
`[0, ∞)^2` is `(0, b₀ / (1 - lam))` where `lam ∈ (-1, 1)` is the unique root of
`cubicFun₁ α β (b₀ ^ 2) γ₀`. -/
theorem isMinOn_scalarObj_iff_case2a {α β b₀ γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hb₀ : 0 < b₀) (hcond : α * (γ₀ - α / β ^ 2) < -b₀ ^ 2 / 8) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 b₀ γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      ∃ lam ∈ Set.Ioo (-1 : ℝ) 1,
        cubicFun₁ α β (b₀ ^ 2) γ₀ lam = 0 ∧ x = (0, b₀ / (1 - lam)) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, _⟩ :=
    existsUnique_root_cubicFun₁_Ioo α β (b₀ ^ 2) γ₀ hα hβ (sq_pos_of_pos hb₀) hcond
  have hiff : ∀ mu ∈ Set.Ioo (-1 : ℝ) 1, cubicFun₁ α β (b₀ ^ 2) γ₀ mu = 0 →
      ((x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
        IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 b₀ γ₀ p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
        x = (0, b₀ / (1 - mu))) := by
    intro mu hmu hmu_root
    have h1m : 0 < 1 - mu := by linarith [hmu.2]
    have hγ : ((0 : ℝ) ^ 2 - (b₀ / (1 - mu)) ^ 2) / (2 * α) - γ₀ = mu * α / β ^ 2 := by
      rw [cubicFun₁_def] at hmu_root
      have hsq : -(b₀ / (1 - mu)) ^ 2 = 2 * mu * α ^ 2 / β ^ 2 + 2 * α * γ₀ := by
        rw [div_pow]; linarith
      rw [zero_pow (by norm_num), zero_sub, hsq]; field_simp [hα, hβ.ne']; ring
    exact isMinOn_scalarObj_of_kkt hα hβ hmu le_rfl (div_nonneg hb₀.le h1m.le)
      (mul_zero _) (mul_div_cancel₀ b₀ h1m.ne') hγ
  exact ⟨fun h ↦ ⟨lam, hlam, hroot, (hiff lam hlam hroot).mp h⟩,
    fun ⟨mu, hmu, hmu_root, hx⟩ ↦ (hiff mu hmu hmu_root).mpr hx⟩

/-- Case (ii)(b) of scalar minimization: when `a₀ = 0`, `0 < b₀`, and
`-b₀ ^ 2 / 8 ≤ α * (γ₀ - α / β ^ 2)`, the minimizers of `scalarObj α β 0 b₀ γ₀` on
`[0, ∞)^2` are precisely the points `(a, b₀ / 2)` with `0 ≤ a` and
`a ^ 2 = 2 * α * (γ₀ - α / β ^ 2) + b₀ ^ 2 / 4`. -/
theorem isMinOn_scalarObj_iff_case2b {α β b₀ γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hb₀ : 0 < b₀) (hcond : -b₀ ^ 2 / 8 ≤ α * (γ₀ - α / β ^ 2)) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 b₀ γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      0 ≤ x.1 ∧ x.2 = b₀ / 2 ∧ x.1 ^ 2 = 2 * α * (γ₀ - α / β ^ 2) + b₀ ^ 2 / 4 :=
  isMinOn_scalarObj_case2b_gen hα hβ hb₀.le hcond

/-- Case (iii)(a) of scalar minimization: when `0 < a₀`, `b₀ = 0`, and
`a₀ ^ 2 / 8 < α * (γ₀ + α / β ^ 2)`, the unique minimizer of `scalarObj α β a₀ 0 γ₀` on
`[0, ∞)^2` is `(a₀ / (1 + lam), 0)` where `lam ∈ (-1, 1)` is the unique root of
`cubicFun₂ α β (a₀ ^ 2) γ₀`. -/
theorem isMinOn_scalarObj_iff_case3a {α β a₀ γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (ha₀ : 0 < a₀) (hcond : a₀ ^ 2 / 8 < α * (γ₀ + α / β ^ 2)) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β a₀ 0 γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      ∃ lam ∈ Set.Ioo (-1 : ℝ) 1,
        cubicFun₂ α β (a₀ ^ 2) γ₀ lam = 0 ∧ x = (a₀ / (1 + lam), 0) := by
  have hcond' : (-α) * (γ₀ - (-α) / β ^ 2) < -a₀ ^ 2 / 8 := by
    linarith [show (-α) * (γ₀ - (-α) / β ^ 2) = -(α * (γ₀ + α / β ^ 2)) by ring]
  rw [isMinOn_scalarObj_swap_iff,
    isMinOn_scalarObj_iff_case2a (neg_ne_zero.mpr hα) hβ ha₀ hcond']
  constructor
  · rintro ⟨mu, hmu, hmu_root, hxy⟩
    refine ⟨-mu, ⟨by linarith [hmu.2], by linarith [hmu.1]⟩,
      by rw [cubicFun₂_eq_cubicFun₁_neg, neg_neg]; exact hmu_root, ?_⟩
    ext <;> [exact (congrArg Prod.snd hxy).trans (by ring); exact congrArg Prod.fst hxy]
  · rintro ⟨lam, hlam, hlam_root, hxy⟩
    refine ⟨-lam, ⟨by linarith [hlam.2], by linarith [hlam.1]⟩,
      by rwa [← cubicFun₂_eq_cubicFun₁_neg], ?_⟩
    subst hxy; ext <;> [rfl; (dsimp; ring)]

/-- Case (iii)(b) of scalar minimization: when `0 < a₀`, `b₀ = 0`, and
`α * (γ₀ + α / β ^ 2) ≤ a₀ ^ 2 / 8`, the minimizers of `scalarObj α β a₀ 0 γ₀` on `[0, ∞)^2`
are precisely the points `(a₀ / 2, b)` with `0 ≤ b` and
`b ^ 2 = -2 * α * (γ₀ + α / β ^ 2) + a₀ ^ 2 / 4`. -/
theorem isMinOn_scalarObj_iff_case3b {α β a₀ γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (ha₀ : 0 < a₀) (hcond : α * (γ₀ + α / β ^ 2) ≤ a₀ ^ 2 / 8) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β a₀ 0 γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      x.1 = a₀ / 2 ∧ 0 ≤ x.2 ∧ x.2 ^ 2 = -2 * α * (γ₀ + α / β ^ 2) + a₀ ^ 2 / 4 := by
  have hcond' : -a₀ ^ 2 / 8 ≤ (-α) * (γ₀ - (-α) / β ^ 2) := by
    linarith [show (-α) * (γ₀ - (-α) / β ^ 2) = -(α * (γ₀ + α / β ^ 2)) by ring]
  rw [isMinOn_scalarObj_swap_iff,
    isMinOn_scalarObj_iff_case2b (neg_ne_zero.mpr hα) hβ ha₀ hcond',
    show 2 * (-α) * (γ₀ - (-α) / β ^ 2) + a₀ ^ 2 / 4 =
      -2 * α * (γ₀ + α / β ^ 2) + a₀ ^ 2 / 4 by ring]
  tauto

/-- Case (iv)(a) of scalar minimization: when `a₀ = 0`, `b₀ = 0`, and `α ^ 2 / β ^ 2 < α * γ₀`,
the minimizers of `scalarObj α β 0 0 γ₀` on `[0, ∞)^2` are precisely the points `(a, 0)` with
`0 ≤ a` and `a ^ 2 = 2 * α * (γ₀ - α / β ^ 2)`. -/
theorem isMinOn_scalarObj_iff_case4a {α β γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hcond : α ^ 2 / β ^ 2 < α * γ₀) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 0 γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      0 ≤ x.1 ∧ x.1 ^ 2 = 2 * α * (γ₀ - α / β ^ 2) ∧ x.2 = 0 := by
  have hcond' : -(0 : ℝ) ^ 2 / 8 ≤ α * (γ₀ - α / β ^ 2) := by
    linarith [show α * (γ₀ - α / β ^ 2) = α * γ₀ - α ^ 2 / β ^ 2 by ring]
  rw [isMinOn_scalarObj_case2b_gen hα hβ le_rfl hcond']
  simp only [zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  tauto

/-- Case (iv)(b) of scalar minimization: when `a₀ = 0`, `b₀ = 0`, and
`|α * γ₀| ≤ α ^ 2 / β ^ 2`, `(0, 0)` is the unique minimizer of `scalarObj α β 0 0 γ₀` on
`[0, ∞)^2`. -/
theorem isMinOn_scalarObj_iff_case4b {α β γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hcond : |α * γ₀| ≤ α ^ 2 / β ^ 2) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 0 γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      x = (0, 0) := by
  have habs : |β ^ 2 * γ₀ / α| ≤ 1 := by
    have hmul : β ^ 2 * |α * γ₀| ≤ α ^ 2 := by
      calc β ^ 2 * |α * γ₀| ≤ β ^ 2 * (α ^ 2 / β ^ 2) := by gcongr
        _ = α ^ 2 := by field_simp [hβ.ne']
    have heq : |β ^ 2 * γ₀ / α| = (β ^ 2 * |α * γ₀|) / α ^ 2 := by
      rw [abs_div, abs_mul, abs_sq, abs_mul]; field_simp [abs_ne_zero.mpr hα]; rw [sq_abs]
    rw [heq, div_le_one (sq_pos_of_ne_zero hα)]; exact hmul
  have hc1 : 0 ≤ 1 - β ^ 2 * γ₀ / α := by linarith [(abs_le.mp habs).2]
  have hc2 : 0 ≤ 1 + β ^ 2 * γ₀ / α := by linarith [(abs_le.mp habs).1]
  have hw_val : scalarObj α β 0 0 γ₀ 0 0 = β ^ 2 * γ₀ ^ 2 := by rw [scalarObj_def]; ring
  constructor
  · rintro ⟨_, hmin⟩
    have hle : scalarObj α β 0 0 γ₀ x.1 x.2 ≤ β ^ 2 * γ₀ ^ 2 :=
      hw_val ▸ hmin (Set.mk_mem_prod le_rfl le_rfl)
    rw [scalarObj_case4b_eq hα] at hle
    have hnn1 : 0 ≤ (1 - β ^ 2 * γ₀ / α) * x.1 ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 + β ^ 2 * γ₀ / α) * x.2 ^ 2 := by positivity
    have hz3 : β ^ 2 * (x.1 ^ 2 - x.2 ^ 2) ^ 2 / (4 * α ^ 2) = 0 := by
      have : 0 ≤ β ^ 2 * (x.1 ^ 2 - x.2 ^ 2) ^ 2 / (4 * α ^ 2) := by positivity
      linarith
    have hsq_eq : x.1 ^ 2 = x.2 ^ 2 := by
      have h1 : β ^ 2 * (x.1 ^ 2 - x.2 ^ 2) ^ 2 = 0 := by
        have := congrArg (· * (4 * α ^ 2)) hz3; field_simp [hα] at this; simpa using this
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by positivity)))
    have hsum : (1 - β ^ 2 * γ₀ / α) * x.1 ^ 2 + (1 + β ^ 2 * γ₀ / α) * x.2 ^ 2 = 0 := by
      linarith
    rw [← hsq_eq] at hsum
    have hx1sq : x.1 ^ 2 = 0 := by linarith
    exact Prod.ext (sq_eq_zero_iff.mp hx1sq) (sq_eq_zero_iff.mp (hsq_eq.symm.trans hx1sq))
  · rintro rfl
    refine ⟨Set.mk_mem_prod le_rfl le_rfl, fun y _ ↦ ?_⟩
    change scalarObj α β 0 0 γ₀ 0 0 ≤ scalarObj α β 0 0 γ₀ y.1 y.2
    rw [hw_val, scalarObj_case4b_eq hα]
    linarith [show 0 ≤ (1 - β ^ 2 * γ₀ / α) * y.1 ^ 2 + (1 + β ^ 2 * γ₀ / α) * y.2 ^ 2 +
        β ^ 2 * (y.1 ^ 2 - y.2 ^ 2) ^ 2 / (4 * α ^ 2) by positivity]

/-- Case (iv)(c) of scalar minimization: when `a₀ = 0`, `b₀ = 0`, and `α * γ₀ < -α ^ 2 / β ^ 2`,
the minimizers of `scalarObj α β 0 0 γ₀` on `[0, ∞)^2` are precisely the points `(0, b)` with
`0 ≤ b` and `b ^ 2 = -2 * α * (γ₀ + α / β ^ 2)`. -/
theorem isMinOn_scalarObj_iff_case4c {α β γ₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hcond : α * γ₀ < -α ^ 2 / β ^ 2) {x : ℝ × ℝ} :
    (x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 0 γ₀ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) x) ↔
      x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ^ 2 = -2 * α * (γ₀ + α / β ^ 2) := by
  have hcond' : (-α) ^ 2 / β ^ 2 < (-α) * γ₀ := by
    linarith [show (-α) ^ 2 / β ^ 2 = α ^ 2 / β ^ 2 by ring,
      show (-α) * γ₀ = -(α * γ₀) by ring, show -α ^ 2 / β ^ 2 = -(α ^ 2 / β ^ 2) by ring]
  rw [isMinOn_scalarObj_swap_iff,
    isMinOn_scalarObj_iff_case4a (neg_ne_zero.mpr hα) hβ hcond',
    show 2 * (-α) * (γ₀ - (-α) / β ^ 2) = -2 * α * (γ₀ + α / β ^ 2) by ring]
  tauto

/-! ### Numerical Root Brackets for Example 3.2 -/

private lemma neg_three_div_sub_bounds {lo lam hi target : ℝ} (hlo : lo < lam) (hhi : lam < hi)
    (h1m_hi : 0 < 1 - hi) (h1m_lam : 0 < 1 - lam)
    (h1 : target - 5e-6 < -3 / (1 - hi)) (h2 : -3 / (1 - lo) < target + 5e-6) :
    |-3 / (1 - lam) - target| < 5e-6 := by
  have hpos1 : 3 / (1 - lam) < 3 / (1 - hi) := by gcongr
  have hpos2 : 3 / (1 - lo) < 3 / (1 - lam) := by gcongr
  have hlower : -3 / (1 - hi) < -3 / (1 - lam) := by rw [neg_div, neg_div]; linarith
  have hupper : -3 / (1 - lam) < -3 / (1 - lo) := by rw [neg_div, neg_div]; linarith
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Rigorous root bracket and projected-coordinate error bounds for the quintic root of
$(2, -3, 4)$ with $\alpha = 5$ and $\beta = 1$. -/
theorem ex1_pt1_root_bounds {lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : quinticFun 5 1 (-5) 13 4 lam = 0) :
    (-0.524165 < lam ∧ lam < -0.524155) ∧
      |2 / (1 + lam) - 4.20311| < 5e-6 ∧
      |-3 / (1 - lam) - (-1.96830)| < 5e-6 ∧
      |4 + 5 * lam - 1.37919| < 5e-6 := by
  have hanti := quinticFun_strictAntiOn_Ioo 5 1 (-5) 13 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let lo : ℝ := -0.5241616
  let hi : ℝ := -0.5241615
  have hlo_mem : lo ∈ Set.Ioo (-1 : ℝ) 1 := by dsimp [lo]; constructor <;> norm_num
  have hhi_mem : hi ∈ Set.Ioo (-1 : ℝ) 1 := by dsimp [hi]; constructor <;> norm_num
  have hlo_pos : 0 < quinticFun 5 1 (-5) 13 4 lo := by rw [quinticFun_def]; dsimp [lo]; norm_num
  have hhi_neg : quinticFun 5 1 (-5) 13 4 hi < 0 := by rw [quinticFun_def]; dsimp [hi]; norm_num
  have hlo_lt : lo < lam := lt_of_not_ge fun h ↦ (eq_or_lt_of_le h).elim
    (fun h ↦ by subst h; linarith) fun h ↦ by have := hanti hlam hlo_mem h; linarith
  have hlt_hi : lam < hi := lt_of_not_ge fun h ↦ (eq_or_lt_of_le h).elim
    (fun h ↦ by subst h; linarith) fun h ↦ by have := hanti hhi_mem hlam h; linarith
  have hb1 : |2 / (1 + lam) - 4.20311| < 5e-6 := by
    have hupper : 2 / (1 + lam) < 2 / (1 + lo) := by gcongr
    have hlower : 2 / (1 + hi) < 2 / (1 + lam) := by gcongr; linarith [hlam.1]
    rw [abs_sub_lt_iff]; dsimp [lo, hi] at hupper hlower; constructor <;> linarith
  have hb2 : |-3 / (1 - lam) - (-1.96830)| < 5e-6 :=
    neg_three_div_sub_bounds hlo_lt hlt_hi (by dsimp [hi]; norm_num) (by linarith [hlam.2])
      (by dsimp [hi]; norm_num) (by dsimp [lo]; norm_num)
  have hb3 : |4 + 5 * lam - 1.37919| < 5e-6 := by
    rw [abs_sub_lt_iff]; dsimp [lo, hi] at hlo_lt hlt_hi; constructor <;> linarith
  exact ⟨⟨by dsimp [lo] at hlo_lt; linarith, by dsimp [hi] at hlt_hi; linarith⟩, hb1, hb2, hb3⟩

/-- Rigorous root bracket and projected-coordinate error bounds for the boundary cubic root of
$(0, -3, 3)$ with $\alpha = 5$ and $\beta = 1$. -/
theorem ex1_pt2_root_bounds {lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : cubicFun₁ 5 1 9 3 lam = 0) :
    (-0.66494 < lam ∧ lam < -0.66493) ∧
      |-3 / (1 - lam) - (-1.80187)| < 5e-6 ∧
      |3 + 5 * lam - (-0.32467)| < 5e-6 := by
  have hmono := cubicFun₁_strictMonoOn_Iio 5 1 9 3 (by norm_num) (by norm_num) (by norm_num)
  let lo : ℝ := -0.6649349
  let hi : ℝ := -0.6649348
  have hlo_mem : lo < 1 := by dsimp [lo]; norm_num
  have hhi_mem : hi < 1 := by dsimp [hi]; norm_num
  have hlo_neg : cubicFun₁ 5 1 9 3 lo < 0 := by rw [cubicFun₁_def]; dsimp [lo]; norm_num
  have hhi_pos : 0 < cubicFun₁ 5 1 9 3 hi := by rw [cubicFun₁_def]; dsimp [hi]; norm_num
  have hlo_lt : lo < lam := lt_of_not_ge fun h ↦ (eq_or_lt_of_le h).elim
    (fun h ↦ by subst h; linarith) fun h ↦ by have := hmono hlam.2 hlo_mem h; linarith
  have hlt_hi : lam < hi := lt_of_not_ge fun h ↦ (eq_or_lt_of_le h).elim
    (fun h ↦ by subst h; linarith) fun h ↦ by have := hmono hhi_mem hlam.2 h; linarith
  have hb1 : |-3 / (1 - lam) - (-1.80187)| < 5e-6 :=
    neg_three_div_sub_bounds hlo_lt hlt_hi (by dsimp [hi]; norm_num) (by linarith)
      (by dsimp [hi]; norm_num) (by dsimp [lo]; norm_num)
  have hb2 : |3 + 5 * lam - (-0.32467)| < 5e-6 := by
    rw [abs_sub_lt_iff]; dsimp [lo, hi] at hlo_lt hlt_hi; constructor <;> linarith
  exact ⟨⟨by dsimp [lo] at hlo_lt; linarith, by dsimp [hi] at hlt_hi; linarith⟩, hb1, hb2⟩

end Papers.arxiv_2206_04878
