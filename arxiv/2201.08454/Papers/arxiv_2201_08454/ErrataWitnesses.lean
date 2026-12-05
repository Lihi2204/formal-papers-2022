module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concetta Laurita, "An error estimate for
   the Gauss-Jacobi-Lobatto quadrature rule", arXiv:2201.08454,
   https://arxiv.org/abs/2201.08454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.BestApprox
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiLobatto

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Errata Counterexample Witnesses for Gauss–Jacobi–Lobatto Quadrature Estimates

Genuine-carrier Lean counterexamples and sharpness witnesses for discrepancies in the compiled
source paper `Laurita.tex`:

* **Endpoint asymptotic parameter mismatch**: `erratum_endpoint_one_param_mismatch`,
  `erratum_near_one_param_mismatch`, `erratum_endpoint_neg_one_param_mismatch`, and
  `erratum_near_neg_one_param_mismatch` show that `orthonormalJacobiPoly γ δ n` grows like
  `n ^ (γ + 1 / 2)` near `1` and `n ^ (δ + 1 / 2)` near `-1`, refuting bounds stated in terms of
  external parameters `α, β`.
* **Unboundedness of singular rational factors**: `erratum_lemma_ratio_left_unbounded` and
  `erratum_lemma_ratio_right_unbounded` show `(t - t_1)^2 / (1 + t)` and `(t - t_n)^2 / (1 - t)`
  are unbounded on `(-1, 1)` at `n = 1, α = 0, β = 0`.
* **Boundary factor and endpoint-step failures**: `erratum_boundary_factor_left_zero`,
  `erratum_boundary_factor_right_zero`, `erratum_delta_left_not_le_phi`, and
  `erratum_delta_right_not_le_phi` refute `1 ± t_k ∼ 1 ± t` and `Δt_0, Δt_n ≤ C φ(t) / n` on the
  outer subintervals `(-1, t_1]` and `[t_n, 1)`.
* **Failure of low-order estimates for `r < 2 α + 2` and `r < 2 β + 2`**: using
  `f_m(t) = ((1 + t) / 2)^m` and reflection `g(t) = f(-t)`, `erratum_first_inequality_r1`,
  `erratum_quadr_error_est_r1`, `erratum_estimater1_bound`, `erratum_quadr_error_est_r2`, and
  `erratum_quadr_error_est_left_r2` refute the unweighted-trace inequality and quadrature error
  estimates at `r = 1` (`α = 0, β = 0`), `r = 2` (`α = 1, β = 0`), and `r = 2` (`α = 0, β = 1`).
* **Favard inequality weight and integrability conditions**:
  `erratum_favard_general_weight` and `erratum_favard_jacobi_lp_nonintegrable` refute the weighted
  Favard inequality on weights vanishing on an open subinterval and show `1 ∉ L^2_{w^{-1/2, 0}}`.
-/

public section
noncomputable section

open Filter MeasureTheory PaperLib.Polynomial Polynomial Set
open scoped Nat Real Topology

namespace Papers.arxiv_2201_08454

/-! ### (a) Endpoint and near-endpoint asymptotic parameter mismatch -/

private lemma lt_mul_rpow_three_halves {C c : ℝ} (hc : 0 < c) {n : ℕ} (hn1 : 1 ≤ n)
    (hCn : C / c < (n : ℝ)) :
    C * (n : ℝ) ^ ((0 : ℝ) + 1 / 2) < c * (n : ℝ) ^ ((1 : ℝ) + 1 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hCcn : C < c * (n : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hCn
  have hpow : (n : ℝ) ^ ((1 : ℝ) + 1 / 2) = (n : ℝ) * (n : ℝ) ^ ((0 : ℝ) + 1 / 2) := by
    rw [show (0 : ℝ) + 1 / 2 = 1 / 2 by ring, Real.rpow_add hn_pos, Real.rpow_one]
  calc C * (n : ℝ) ^ ((0 : ℝ) + 1 / 2)
      < (c * (n : ℝ)) * (n : ℝ) ^ ((0 : ℝ) + 1 / 2) :=
        mul_lt_mul_of_pos_right hCcn (Real.rpow_pos_of_pos hn_pos _)
    _ = c * (n : ℝ) ^ ((1 : ℝ) + 1 / 2) := by rw [hpow]; ring

private lemma exists_near_endpoint_params {c_int c₁ C c : ℝ}
    (hc_int : 0 < c_int) (hc₁ : 0 < c₁) :
    ∃ n : ℕ, 1 ≤ n ∧ C / c < (n : ℝ) ∧
      0 < min c_int c₁ / (2 * (n : ℝ) ^ 2) ∧
      min c_int c₁ / (2 * (n : ℝ) ^ 2) < 1 ∧
      min c_int c₁ / (2 * (n : ℝ) ^ 2) ≤ c_int / (n : ℝ) ^ 2 ∧
      min c_int c₁ / (2 * (n : ℝ) ^ 2) ≤ c₁ / (n : ℝ) ^ 2 := by
  set d : ℝ := min c_int c₁
  have hd_pos : 0 < d := lt_min hc_int hc₁
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C / c)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt d
  set n : ℕ := max (max n₀ n₁) 2
  have hn2 : 2 ≤ n := le_max_right _ _
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hd_lt : d < 2 * (n : ℝ) ^ 2 := by
    have h1 : (n₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith [hn₁]
  refine ⟨n, by omega, lt_of_lt_of_le hn₀ (Nat.cast_le.mpr
    (le_trans (le_max_left _ _) (le_max_left _ _))), by positivity,
    (div_lt_one (by positivity)).mpr hd_lt, ?_, ?_⟩
  · rw [show d / (2 * (n : ℝ) ^ 2) = (d / 2) / (n : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith [min_le_left c_int c₁]) (by positivity)
  · rw [show d / (2 * (n : ℝ) ^ 2) = (d / 2) / (n : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith [min_le_right c_int c₁]) (by positivity)

/-- For `γ = 1, δ = 0`, `(orthonormalJacobiPoly 1 0 n).eval 1` grows like `n ^ (3 / 2)` and
cannot be bounded by `C * n ^ (0 + 1 / 2)`. -/
theorem erratum_endpoint_one_param_mismatch :
    ∀ C > 0, ∃ n : ℕ, 1 ≤ n ∧
      C * (n : ℝ) ^ ((0 : ℝ) + 1 / 2) < (orthonormalJacobiPoly 1 0 n).eval 1 := by
  intro C _hC
  obtain ⟨c, hc, _, _, hbd⟩ :=
    exists_pos_orthonormalJacobiPoly_eval_one_bounds (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C / c)
  set n : ℕ := max n₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hCn : C / c < (n : ℝ) := lt_of_lt_of_le hn₀ (Nat.cast_le.mpr (le_max_left _ _))
  exact ⟨n, hn1, (lt_mul_rpow_three_halves hc hn1 hCn).trans_le (hbd n hn1).1⟩

/-- For `γ = 1, δ = 0`, `|(orthonormalJacobiPoly 1 0 n).eval t|` exceeds `C * n ^ (0 + 1 / 2)` at
interior points `t ∈ (-1, 1)` arbitrarily close to `1` in every `O(n⁻²)` neighborhood. -/
theorem erratum_near_one_param_mismatch :
    ∀ c_int > 0, ∀ C > 0, ∃ n : ℕ, 1 ≤ n ∧
      ∃ t ∈ Set.Icc (1 - c_int / (n : ℝ) ^ 2) 1,
        t ∈ Set.Ioo (-1 : ℝ) 1 ∧
        C * (n : ℝ) ^ ((0 : ℝ) + 1 / 2) < |(orthonormalJacobiPoly 1 0 n).eval t| := by
  intro c_int hc_int C _hC
  obtain ⟨c₁, hc₁, c, hc, _, _, hbd⟩ :=
    exists_pos_orthonormalJacobiPoly_near_one_bounds (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨n, hn1, hCn, hδ_pos, hδ_lt1, hδ_cint, hδ_c1⟩ :=
    exists_near_endpoint_params (C := C) (c := c) hc_int hc₁
  set t : ℝ := 1 - min c_int c₁ / (2 * (n : ℝ) ^ 2)
  refine ⟨n, hn1, t, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    (lt_mul_rpow_three_halves hc hn1 hCn).trans_le
      (hbd n hn1 t ⟨by linarith, by linarith⟩).1⟩

/-- For `γ = 0, δ = 1`, `|(orthonormalJacobiPoly 0 1 n).eval (-1)|` grows like `n ^ (3 / 2)` and
cannot be bounded by `C * n ^ (0 + 1 / 2)`. -/
theorem erratum_endpoint_neg_one_param_mismatch :
    ∀ C > 0, ∃ n : ℕ, 1 ≤ n ∧
      C * (n : ℝ) ^ ((0 : ℝ) + 1 / 2) < |(orthonormalJacobiPoly 0 1 n).eval (-1)| := by
  intro C _hC
  obtain ⟨c, hc, _, _, hbd⟩ :=
    exists_pos_abs_orthonormalJacobiPoly_eval_neg_one_bounds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C / c)
  set n : ℕ := max n₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hCn : C / c < (n : ℝ) := lt_of_lt_of_le hn₀ (Nat.cast_le.mpr (le_max_left _ _))
  exact ⟨n, hn1, (lt_mul_rpow_three_halves hc hn1 hCn).trans_le (hbd n hn1).1⟩

/-- For `γ = 0, δ = 1`, `|(orthonormalJacobiPoly 0 1 n).eval t|` exceeds `C * n ^ (0 + 1 / 2)` at
interior points `t ∈ (-1, 1)` arbitrarily close to `-1` in every `O(n⁻²)` neighborhood. -/
theorem erratum_near_neg_one_param_mismatch :
    ∀ c_int > 0, ∀ C > 0, ∃ n : ℕ, 1 ≤ n ∧
      ∃ t ∈ Set.Icc (-1 : ℝ) (-1 + c_int / (n : ℝ) ^ 2),
        t ∈ Set.Ioo (-1 : ℝ) 1 ∧
        C * (n : ℝ) ^ ((0 : ℝ) + 1 / 2) < |(orthonormalJacobiPoly 0 1 n).eval t| := by
  intro c_int hc_int C _hC
  obtain ⟨c₁, hc₁, c, hc, _, _, hbd⟩ :=
    exists_pos_orthonormalJacobiPoly_near_neg_one_bounds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨n, hn1, hCn, hδ_pos, hδ_lt1, hδ_cint, hδ_c1⟩ :=
    exists_near_endpoint_params (C := C) (c := c) hc_int hc₁
  set t : ℝ := -1 + min c_int c₁ / (2 * (n : ℝ) ^ 2)
  refine ⟨n, hn1, t, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    (lt_mul_rpow_three_halves hc hn1 hCn).trans_le
      (hbd n hn1 t ⟨by linarith, by linarith⟩).1⟩

/-! ### (b) Unboundedness of `(t - t₁)² / (1 + t)` and `(t - tₙ)² / (1 - t)` on `(-1, 1)` -/

/-- At `n = 1`, `α = 0`, `β = 0` (where `t₁ = 0`), `(t - t₁)² / (1 + t)` is unbounded above on
`(-1, 1)` as `t → -1⁺`. -/
theorem erratum_lemma_ratio_left_unbounded (C : ℝ) :
    ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
      C < (t - gaussJacobiLobattoNode 0 0 1 1) ^ 2 / (1 + t) := by
  have ht1 : gaussJacobiLobattoNode 0 0 1 1 = 0 := gaussJacobiLobattoNode_legendre_one.2.1
  set M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right _ _
  set ε : ℝ := 1 / (4 * (M + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set t : ℝ := -1 + ε
  refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
  rw [ht1, sub_zero]
  have ht_le : t ≤ -7 / 8 := by dsimp [t]; linarith
  have ht_sq : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have h1t : 1 + t = ε := by dsimp [t]; ring
  rw [h1t]
  have hcalc : (t ^ 2) / ε ≥ (1 / 4 : ℝ) / ε := div_le_div_of_nonneg_right ht_sq hε_pos.le
  have hval : (1 / 4 : ℝ) / ε = M + 1 := by
    dsimp [ε]; field_simp
  linarith [le_max_left C 1]

/-- At `n = 1`, `α = 0`, `β = 0` (where `t₁ = 0`), `(t - t₁)² / (1 - t)` is unbounded above on
`(-1, 1)` as `t → 1⁻`. -/
theorem erratum_lemma_ratio_right_unbounded (C : ℝ) :
    ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
      C < (t - gaussJacobiLobattoNode 0 0 1 1) ^ 2 / (1 - t) := by
  have ht1 : gaussJacobiLobattoNode 0 0 1 1 = 0 := gaussJacobiLobattoNode_legendre_one.2.1
  set M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right _ _
  set ε : ℝ := 1 / (4 * (M + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set t : ℝ := 1 - ε
  refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
  rw [ht1, sub_zero]
  have ht_ge : 7 / 8 ≤ t := by dsimp [t]; linarith
  have ht_sq : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have h1t : 1 - t = ε := by dsimp [t]; ring
  rw [h1t]
  have hcalc : (t ^ 2) / ε ≥ (1 / 4 : ℝ) / ε := div_le_div_of_nonneg_right ht_sq hε_pos.le
  have hval : (1 / 4 : ℝ) / ε = M + 1 := by
    dsimp [ε]; field_simp
  linarith [le_max_left C 1]

/-! ### (c) Boundary factor and endpoint-step failures on outer subintervals -/

/-- On the left outer interval `(-1, t₁]`, the interval is nonempty, `1 + t₀ = 0`, and
`1 + t > 0`, so `1 + t` is never bounded by `C * (1 + t₀)`. -/
theorem erratum_boundary_factor_left_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (C : ℝ) :
    (Set.Ioc (-1 : ℝ) (gaussJacobiLobattoNode α β n 1)).Nonempty ∧
      ∀ t ∈ Set.Ioc (-1 : ℝ) (gaussJacobiLobattoNode α β n 1),
        C * (1 + gaussJacobiLobattoNode α β n 0) < 1 + t := by
  have hlt : -1 < gaussJacobiLobattoNode α β n 1 := by
    have h0 : gaussJacobiLobattoNode α β n 0 < gaussJacobiLobattoNode α β n 1 :=
      strictMono_gaussJacobiLobattoNode hα hβ n (by simp)
    simpa [gaussJacobiLobattoNode_zero] using h0
  refine ⟨⟨gaussJacobiLobattoNode α β n 1, hlt, le_rfl⟩, fun t ht ↦ ?_⟩
  rw [gaussJacobiLobattoNode_zero]
  linarith [ht.1]

/-- On the right outer interval `[tₙ, 1)`, the interval is nonempty, `1 - t_{n+1} = 0`, and
`1 - t > 0`, so `1 - t` is never bounded by `C * (1 - t_{n+1})`. -/
theorem erratum_boundary_factor_right_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (C : ℝ) :
    (Set.Ico (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) 1).Nonempty ∧
      ∀ t ∈ Set.Ico (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) 1,
        C * (1 - gaussJacobiLobattoNode α β n (Fin.last (n + 1))) < 1 - t := by
  have hlt : gaussJacobiLobattoNode α β n ⟨n, by omega⟩ < 1 := by
    have h0 := strictMono_gaussJacobiLobattoNode hα hβ n
      (show (⟨n, by omega⟩ : Fin (n + 2)) < Fin.last (n + 1) by simp [Fin.lt_def])
    simpa [gaussJacobiLobattoNode_last] using h0
  refine ⟨⟨gaussJacobiLobattoNode α β n ⟨n, by omega⟩, le_rfl, hlt⟩, fun t ht ↦ ?_⟩
  rw [gaussJacobiLobattoNode_last]
  linarith [ht.2]

/-- On `(-1, t₁]`, `Δt₀ = t₁ - t₀ > 0` while `φ(t) → 0` as `t → -1⁺`, so `Δt₀ ≤ C φ(t) / n`
fails near `-1`. -/
theorem erratum_delta_left_not_le_phi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ t ∈ Set.Ioc (-1 : ℝ) (gaussJacobiLobattoNode α β n 1),
      C * (jacobiPhi t / (n : ℝ)) <
        gaussJacobiLobattoNode α β n 1 - gaussJacobiLobattoNode α β n 0 := by
  have hmono := strictMono_gaussJacobiLobattoNode hα hβ n
  have hlt : (0 : Fin (n + 2)) < 1 := by simp
  have hΔ_pos : 0 < gaussJacobiLobattoNode α β n 1 - gaussJacobiLobattoNode α β n 0 :=
    sub_pos.mpr (hmono hlt)
  set Δ : ℝ := gaussJacobiLobattoNode α β n 1 - gaussJacobiLobattoNode α β n 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht1_eq : gaussJacobiLobattoNode α β n 1 + 1 = Δ := by
    dsimp [Δ]; rw [gaussJacobiLobattoNode_zero]; ring
  set ε : ℝ := min Δ ((Δ * (n : ℝ) / C) ^ 2 / 4)
  have hε_pos : 0 < ε := lt_min hΔ_pos (by positivity)
  have hε_le_Δ : ε ≤ Δ := min_le_left _ _
  have hε_le_sq : ε ≤ (Δ * (n : ℝ) / C) ^ 2 / 4 := min_le_right _ _
  have hΔ_le2 : Δ ≤ 2 := by
    have hmem := gaussJacobiLobattoNode_mem_Icc hα hβ n 1
    dsimp [Δ]; rw [gaussJacobiLobattoNode_zero]; linarith [hmem.2]
  set t : ℝ := -1 + ε
  refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
  have h1t2 : 1 - t ^ 2 < (Δ * (n : ℝ) / C) ^ 2 := by
    have heq : 1 - t ^ 2 = ε * (2 - ε) := by dsimp [t]; ring
    have h2ε : 2 - ε < 2 := by linarith
    have hbd1 : ε * (2 - ε) < 2 * ε := by nlinarith
    have hbd2 : 2 * ε ≤ (Δ * (n : ℝ) / C) ^ 2 / 2 := by linarith
    have hsq_pos : 0 < (Δ * (n : ℝ) / C) ^ 2 := by positivity
    linarith
  have hphi : jacobiPhi t < Δ * (n : ℝ) / C := by
    rw [jacobiPhi_def, Real.sqrt_lt' (by positivity)]
    exact h1t2
  calc C * (jacobiPhi t / (n : ℝ))
      < C * ((Δ * (n : ℝ) / C) / (n : ℝ)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hphi hn_pos) hC
    _ = Δ := by field_simp [hC.ne', hn_pos.ne']

/-- On `[tₙ, 1)`, `Δtₙ = t_{n+1} - tₙ > 0` while `φ(t) → 0` as `t → 1⁻`, so `Δtₙ ≤ C φ(t) / n`
fails near `1`. -/
theorem erratum_delta_right_not_le_phi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ t ∈ Set.Ico (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) 1,
      C * (jacobiPhi t / (n : ℝ)) <
        gaussJacobiLobattoNode α β n (Fin.last (n + 1)) -
          gaussJacobiLobattoNode α β n ⟨n, by omega⟩ := by
  have hmono := strictMono_gaussJacobiLobattoNode hα hβ n
  have hlt : (⟨n, by omega⟩ : Fin (n + 2)) < Fin.last (n + 1) := by simp [Fin.lt_def]
  set Δ : ℝ := gaussJacobiLobattoNode α β n (Fin.last (n + 1)) -
    gaussJacobiLobattoNode α β n ⟨n, by omega⟩
  have hΔ_pos : 0 < Δ := sub_pos.mpr (hmono hlt)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htn_eq : 1 - gaussJacobiLobattoNode α β n ⟨n, by omega⟩ = Δ := by
    dsimp [Δ]; rw [gaussJacobiLobattoNode_last]
  set ε : ℝ := min Δ ((Δ * (n : ℝ) / C) ^ 2 / 4)
  have hε_pos : 0 < ε := lt_min hΔ_pos (by positivity)
  have hε_le_Δ : ε ≤ Δ := min_le_left _ _
  have hε_le_sq : ε ≤ (Δ * (n : ℝ) / C) ^ 2 / 4 := min_le_right _ _
  set t : ℝ := 1 - ε
  refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
  have h1t2 : 1 - t ^ 2 < (Δ * (n : ℝ) / C) ^ 2 := by
    have heq : 1 - t ^ 2 = ε * (2 - ε) := by dsimp [t]; ring
    have hbd1 : ε * (2 - ε) < 2 * ε := by nlinarith
    have hbd2 : 2 * ε ≤ (Δ * (n : ℝ) / C) ^ 2 / 2 := by linarith
    have hsq_pos : 0 < (Δ * (n : ℝ) / C) ^ 2 := by positivity
    linarith
  have hphi : jacobiPhi t < Δ * (n : ℝ) / C := by
    rw [jacobiPhi_def, Real.sqrt_lt' (by positivity)]
    exact h1t2
  calc C * (jacobiPhi t / (n : ℝ))
      < C * ((Δ * (n : ℝ) / C) / (n : ℝ)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hphi hn_pos) hC
    _ = Δ := by field_simp [hC.ne', hn_pos.ne']

/-! ### (d) & (e) Counterexample family `f_m(t) = ((1 + t) / 2)^m` -/

private lemma jacobiWeight_zero_zero (t : ℝ) : jacobiWeight 0 0 t = 1 := by
  simp [jacobiWeight_def]

private lemma jacobiWeight_one_zero (t : ℝ) : jacobiWeight 1 0 t = 1 - t := by
  simp [jacobiWeight_def]

private def bumpPoly (m : ℕ) : ℝ[X] := (C (1 / 2 : ℝ) * (1 + X)) ^ m

private def bumpFn (m : ℕ) (t : ℝ) : ℝ := (bumpPoly m).eval t

private lemma bumpFn_eq (m : ℕ) (t : ℝ) : bumpFn m t = ((1 + t) / 2) ^ m := by
  simp only [bumpFn, bumpPoly, eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X]
  ring_nf

private lemma bumpFn_nonneg (m : ℕ) {t : ℝ} (ht : -1 ≤ t) : 0 ≤ bumpFn m t := by
  rw [bumpFn_eq]
  exact pow_nonneg (by linarith) m

private lemma bumpFn_mem_sobolev {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {r : ℕ} (hr : 1 ≤ r)
    (m : ℕ) : MemWeightedSobolev (jacobiWeight α β) 1 r (bumpFn m) :=
  MemWeightedSobolev.poly hα hβ hr (bumpPoly m)

private lemma bumpFn_continuousOn (m : ℕ) : ContinuousOn (bumpFn m) (Set.Icc (-1) 1) :=
  (bumpPoly m).continuous.continuousOn

private lemma deriv_bumpFn (m : ℕ) (t : ℝ) :
    deriv (bumpFn m) t = ((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1) := by
  have hf : bumpFn m = fun x : ℝ ↦ ((1 + x) / 2) ^ m := funext (bumpFn_eq m)
  rw [hf]
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) t := by
    have ha := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    simpa using ha.div_const 2
  have h2 := h1.fun_pow m
  rw [h2.deriv]
  ring

private lemma iteratedDeriv_two_bumpFn {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    iteratedDeriv 2 (bumpFn m) t = ((m : ℝ) * ((m : ℝ) - 1) / 4) * ((1 + t) / 2) ^ (m - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (bumpFn m) = fun x : ℝ ↦ ((m : ℝ) / 2) * ((1 + x) / 2) ^ (m - 1) :=
    funext (deriv_bumpFn m)
  rw [hd]
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) t := by
    have ha := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    simpa using ha.div_const 2
  have h2 := (h1.fun_pow (m - 1)).const_mul ((m : ℝ) / 2)
  rw [h2.deriv, show m - 1 - 1 = m - 2 by omega,
    show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
  ring

private lemma integral_half_one_add_pow (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, ((1 + t) / 2) ^ k = 2 / ((k : ℝ) + 1) := by
  let F : ℝ → ℝ := fun t ↦ (2 / ((k : ℝ) + 1)) * ((1 + t) / 2) ^ (k + 1)
  have hF : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (((1 + t) / 2) ^ k) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) t := by
      have ha := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      simpa using ha.div_const 2
    have h2 := (h1.fun_pow (k + 1)).const_mul (2 / ((k : ℝ) + 1))
    refine h2.congr_deriv ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hk1]
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((1 + t) / 2) ^ k) volume (-1) 1 :=
    (((continuous_const.add continuous_id).div_const 2).pow k).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]
  norm_num [zero_pow (Nat.succ_ne_zero k)]

private lemma weightedL1Norm_jacobiZero_bumpFn (m : ℕ) :
    weightedL1Norm (jacobiWeight 0 0) (bumpFn m) = 2 / ((m : ℝ) + 1) := by
  rw [weightedL1Norm_def]
  have heq : ∫ t in (-1 : ℝ)..1, |bumpFn m t * jacobiWeight 0 0 t| =
      ∫ t in (-1 : ℝ)..1, ((1 + t) / 2) ^ m := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [jacobiWeight_zero_zero, mul_one, abs_of_nonneg (bumpFn_nonneg m ht.1), bumpFn_eq]
  rw [heq, integral_half_one_add_pow m]

private lemma tendsto_weightedL1Norm_deriv_bumpFn_zero :
    Tendsto (fun m : ℕ ↦
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2 : ℝ) (ε ^ 2 / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε ^ 2 / 8 := min_le_right _ _
  set r : ℝ := 1 - δ / 2
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) * r ^ (m - 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_self_mul_const_pow_of_lt_one hr_nn hr_lt1).const_mul r⁻¹
    rw [mul_zero] at h0
    refine h0.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨1, fun m hm ↦ ?_⟩
    rcases m with _ | k
    · omega
    · simp only [Nat.add_one_sub_one, pow_succ']
      field_simp [hr_pos.ne']
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M₁, hM₁⟩ := hlim (ε / 2) (by linarith)
  refine ⟨max M₁ 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmM : M₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_bd : (m : ℝ) * r ^ (m - 1) < ε / 2 := by
    have hdist := hM₁ m hmM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m)
      (pow_nonneg hr_nn _))] at hdist
    exact hdist
  have hcont_int : Continuous
      (fun t : ℝ ↦ |deriv (bumpFn m) t * (jacobiPhi t * jacobiWeight 0 0 t)|) := by
    have h1 : Continuous (deriv (bumpFn m)) := by
      have heq : deriv (bumpFn m) = fun x : ℝ ↦ ((m : ℝ) / 2) * ((1 + x) / 2) ^ (m - 1) :=
        funext (deriv_bumpFn m)
      rw [heq]
      exact (((continuous_const.add continuous_id).div_const 2).pow (m - 1)).const_mul _
    have h2 : Continuous (fun t : ℝ ↦ jacobiPhi t * jacobiWeight 0 0 t) := by
      have heq : (fun t : ℝ ↦ jacobiPhi t * jacobiWeight 0 0 t) = jacobiPhi := by
        ext t; rw [jacobiWeight_zero_zero, mul_one]
      rw [heq]
      exact continuous_jacobiPhi
    exact (h1.mul h2).abs
  have hint_fn : ∀ a b : ℝ, IntervalIntegrable
      (fun t ↦ |deriv (bumpFn m) t * (jacobiPhi t * jacobiWeight 0 0 t)|) volume a b :=
    fun a b ↦ hcont_int.intervalIntegrable a b
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedL1Norm_nonneg _ _), weightedL1Norm_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_fn (-1) (1 - δ))
      (hint_fn (1 - δ) 1)]
  have h_left : ∫ t in (-1 : ℝ)..(1 - δ),
      |deriv (bumpFn m) t * (jacobiPhi t * jacobiWeight 0 0 t)| ≤ (m : ℝ) * r ^ (m - 1) := by
    have hconst : ∫ t in (-1 : ℝ)..(1 - δ), ((m : ℝ) / 2) * r ^ (m - 1) =
        (2 - δ) * (((m : ℝ) / 2) * r ^ (m - 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hle_int : ∫ t in (-1 : ℝ)..(1 - δ),
        |deriv (bumpFn m) t * (jacobiPhi t * jacobiWeight 0 0 t)| ≤
        ∫ t in (-1 : ℝ)..(1 - δ), ((m : ℝ) / 2) * r ^ (m - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint_fn (-1) (1 - δ))
        intervalIntegrable_const fun t ht ↦ ?_
      rw [deriv_bumpFn, jacobiWeight_zero_zero, mul_one]
      have h1t_nn : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
      have h1t_le : (1 + t) / 2 ≤ r := by dsimp [r]; linarith [ht.2]
      have hphi_le : jacobiPhi t ≤ 1 := by
        rw [jacobiPhi_def]; exact Real.sqrt_le_one.mpr (by nlinarith [ht.1, ht.2])
      have hprod_nn : 0 ≤ ((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1) * jacobiPhi t :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h1t_nn _)) (jacobiPhi_nonneg t)
      rw [abs_of_nonneg hprod_nn]
      calc ((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1) * jacobiPhi t
          ≤ ((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1) * 1 :=
            mul_le_mul_of_nonneg_left hphi_le (mul_nonneg (by positivity) (pow_nonneg h1t_nn _))
        _ = ((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1) := mul_one _
        _ ≤ ((m : ℝ) / 2) * r ^ (m - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1t_nn h1t_le _) (by positivity)
    have h2δ : (2 - δ) * (((m : ℝ) / 2) * r ^ (m - 1)) ≤ (m : ℝ) * r ^ (m - 1) := by
      have h_nn : 0 ≤ ((m : ℝ) / 2) * r ^ (m - 1) := mul_nonneg (by positivity) (pow_nonneg hr_nn _)
      calc (2 - δ) * (((m : ℝ) / 2) * r ^ (m - 1))
          ≤ 2 * (((m : ℝ) / 2) * r ^ (m - 1)) := mul_le_mul_of_nonneg_right (by linarith) h_nn
        _ = (m : ℝ) * r ^ (m - 1) := by ring
    exact hle_int.trans (hconst.trans_le h2δ)
  have h_right : ∫ t in (1 - δ)..1,
      |deriv (bumpFn m) t * (jacobiPhi t * jacobiWeight 0 0 t)| ≤ ε / 2 := by
    have hint_d : ∀ a b : ℝ, IntervalIntegrable
        (fun t : ℝ ↦ (ε / 2) * (((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1))) volume a b :=
      fun a b ↦ ((((continuous_const.add continuous_id).div_const 2).pow (m - 1)).const_mul
        ((m : ℝ) / 2) |>.const_mul (ε / 2)).intervalIntegrable a b
    have hle1 : ∫ t in (1 - δ)..1,
        |deriv (bumpFn m) t * (jacobiPhi t * jacobiWeight 0 0 t)| ≤
        ∫ t in (1 - δ)..1, (ε / 2) * (((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1)) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint_fn (1 - δ) 1) (hint_d _ _)
        fun t ht ↦ ?_
      rw [deriv_bumpFn, jacobiWeight_zero_zero, mul_one]
      have h1t_nn : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
      have hprod_nn : 0 ≤ ((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1) * jacobiPhi t :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h1t_nn _)) (jacobiPhi_nonneg t)
      have hphi_le : jacobiPhi t ≤ ε / 2 := by
        rw [jacobiPhi_def, Real.sqrt_le_left (by linarith)]
        have h1mt : 1 - t ≤ δ := by linarith [ht.1]
        have h1pt : 1 + t ≤ 2 := by linarith [ht.2]
        have h1t2 : 1 - t ^ 2 ≤ 2 * δ := by
          have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
          rw [this, mul_comm (2 : ℝ) δ]
          exact mul_le_mul h1mt h1pt (by linarith [ht.1]) hδ_pos.le
        linarith [show 2 * δ ≤ ε ^ 2 / 4 by linarith]
      rw [abs_of_nonneg hprod_nn, mul_comm _ (jacobiPhi t)]
      exact mul_le_mul_of_nonneg_right hphi_le (mul_nonneg (by positivity) (pow_nonneg h1t_nn _))
    have hae_nn : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)),
        0 ≤ (ε / 2) * (((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun t ht ↦
        mul_nonneg (by linarith) (mul_nonneg (by positivity) (pow_nonneg (by linarith [ht.1]) _))
    have hle2 : ∫ t in (1 - δ)..1, (ε / 2) * (((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1)) ≤
        ∫ t in (-1 : ℝ)..1, (ε / 2) * (((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1)) :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl hae_nn
        (hint_d (-1) 1)
    have heq_full : ∫ t in (-1 : ℝ)..1, (ε / 2) * (((m : ℝ) / 2) * ((1 + t) / 2) ^ (m - 1)) =
        ε / 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_half_one_add_pow (m - 1)]
      have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      rw [hm_eq]
      field_simp [hm_ne]
    exact (hle1.trans hle2).trans_eq heq_full
  linarith

private lemma quadrature_sum_legendre_one_bumpFn {m : ℕ} (hm : 1 ≤ m) :
    ∑ k : Fin 3, gaussJacobiLobattoWeight 0 0 1 k *
      |bumpFn m (gaussJacobiLobattoNode 0 0 1 k)| = 1 / 3 + (4 / 3) * (1 / 2 : ℝ) ^ m ∧
    ∑ k : Fin 3, gaussJacobiLobattoWeight 0 0 1 k *
      bumpFn m (gaussJacobiLobattoNode 0 0 1 k) = 1 / 3 + (4 / 3) * (1 / 2 : ℝ) ^ m := by
  have hn := gaussJacobiLobattoNode_legendre_one
  have hw := gaussJacobiLobattoWeight_legendre_one
  have h0 : bumpFn m (-1) = 0 := by rw [bumpFn_eq]; simp [zero_pow (by omega : m ≠ 0)]
  have h1 : bumpFn m 0 = (1 / 2 : ℝ) ^ m := by rw [bumpFn_eq]; norm_num
  have h2 : bumpFn m 1 = 1 := by rw [bumpFn_eq]; norm_num
  have hsum : ∑ k : Fin 3, gaussJacobiLobattoWeight 0 0 1 k *
      bumpFn m (gaussJacobiLobattoNode 0 0 1 k) = 1 / 3 + (4 / 3) * (1 / 2 : ℝ) ^ m := by
    rw [Fin.sum_univ_three]
    change gaussJacobiLobattoWeight 0 0 1 0 * bumpFn m (gaussJacobiLobattoNode 0 0 1 0) +
      gaussJacobiLobattoWeight 0 0 1 1 * bumpFn m (gaussJacobiLobattoNode 0 0 1 1) +
      gaussJacobiLobattoWeight 0 0 1 2 * bumpFn m (gaussJacobiLobattoNode 0 0 1 2) = _
    rw [hn.1, hn.2.1, hn.2.2, hw.1, hw.2.1, hw.2.2, h0, h1, h2]
    ring
  have hsum_abs : ∑ k : Fin 3, gaussJacobiLobattoWeight 0 0 1 k *
      |bumpFn m (gaussJacobiLobattoNode 0 0 1 k)| = 1 / 3 + (4 / 3) * (1 / 2 : ℝ) ^ m := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mem := gaussJacobiLobattoNode_mem_Icc (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) 1 k
    rw [abs_of_nonneg (bumpFn_nonneg m hk_mem.1)]
  exact ⟨hsum_abs, hsum⟩

private lemma tendsto_abs_err_legendre_one_bumpFn :
    Tendsto (fun m : ℕ ↦ |gaussJacobiLobattoError 0 0 1 (bumpFn m)|) atTop (𝓝 (1 / 3 : ℝ)) := by
  have h1 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun m : ℕ ↦ (1 / 3 : ℝ) + (4 / 3) * (1 / 2 : ℝ) ^ m) atTop (𝓝 (1 / 3)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 / 3))
  have hlim : Tendsto (fun m : ℕ ↦ |(2 : ℝ) / ((m : ℝ) + 1) -
      (1 / 3 + (4 / 3) * (1 / 2 : ℝ) ^ m)|) atTop (𝓝 (1 / 3)) := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] using (h1.sub h2).abs
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨1, fun m hm ↦ ?_⟩
  rw [gaussJacobiLobattoError_def]
  have hint_eq : ∫ t in (-1 : ℝ)..1, jacobiWeight 0 0 t * bumpFn m t = 2 / ((m : ℝ) + 1) := by
    have heq : ∫ t in (-1 : ℝ)..1, jacobiWeight 0 0 t * bumpFn m t =
        ∫ t in (-1 : ℝ)..1, ((1 + t) / 2) ^ m := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [jacobiWeight_zero_zero, one_mul, bumpFn_eq]
    rw [heq, integral_half_one_add_pow m]
  rw [hint_eq, (quadrature_sum_legendre_one_bumpFn hm).2]

/-- Failure of the unweighted nodal trace inequality for `α = 0, β = 0, n = 1, r = 1 < 2α + 2`:
`∑ w_k |f(t_k)|` cannot be bounded by `C ‖f w‖₁ + (C / n) ‖f' φ w‖₁` on `W₁¹(w^{0,0}) ∩ C([-1, 1])`.
-/
theorem erratum_first_inequality_r1 :
    ∀ C > 0, ∃ f : ℝ → ℝ,
      MemWeightedSobolev (jacobiWeight 0 0) 1 1 f ∧
      ContinuousOn f (Set.Icc (-1) 1) ∧
      C * weightedL1Norm (jacobiWeight 0 0) f +
        (C / 1) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv f) <
        ∑ k : Fin 3, gaussJacobiLobattoWeight 0 0 1 k *
          |f (gaussJacobiLobattoNode 0 0 1 k)| := by
  intro C hC
  have h1 : Tendsto (fun m : ℕ ↦ C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [weightedL1Norm_jacobiZero_bumpFn] using h0.const_mul C
  have h2 : Tendsto (fun m : ℕ ↦ (C / 1) *
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)))
      atTop (𝓝 0) := by
    simpa using tendsto_weightedL1Norm_deriv_bumpFn_zero.const_mul (C / 1)
  have hsum : Tendsto (fun m : ℕ ↦ C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m) +
      (C / 1) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)))
      atTop (𝓝 0) := by
    simpa using h1.add h2
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨M, hM⟩ := hsum (1 / 3) (by norm_num)
  set m : ℕ := max M 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmM : M ≤ m := le_max_left _ _
  have hlt := hM m hmM
  have hnn : 0 ≤ C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m) +
      (C / 1) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)) :=
    add_nonneg (mul_nonneg hC.le (weightedL1Norm_nonneg _ _))
      (mul_nonneg (div_nonneg hC.le zero_le_one) (weightedL1Norm_nonneg _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
  have hquad := (quadrature_sum_legendre_one_bumpFn hm1).1
  have hge : (1 / 3 : ℝ) ≤ ∑ k : Fin 3, gaussJacobiLobattoWeight 0 0 1 k *
      |bumpFn m (gaussJacobiLobattoNode 0 0 1 k)| := by
    rw [hquad]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  exact ⟨bumpFn m, bumpFn_mem_sobolev (by norm_num) (by norm_num) le_rfl m,
    bumpFn_continuousOn m, hlt.trans_le hge⟩

/-- Failure of the quadrature error estimate at `r = 1 < 2α + 2` (`α = 0, β = 0, n = 1`) for
smooth polynomials in `W₁¹(w^{0,0})`. -/
theorem erratum_quadr_error_est_r1 :
    ∀ C > 0, ∃ f : ℝ → ℝ,
      MemWeightedSobolev (jacobiWeight 0 0) 1 1 f ∧
      ContinuousOn f (Set.Icc (-1) 1) ∧
      (C / (2 * (1 : ℝ)) ^ 1) *
        bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t) 1
          (2 * 1 + 1 - 1) (iteratedDeriv 1 f) <
        |gaussJacobiLobattoError 0 0 1 f| := by
  intro C hC
  have hrhs := tendsto_abs_err_legendre_one_bumpFn
  have hlhs_base : Tendsto (fun m : ℕ ↦
      weightedL1Norm (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t)
        (iteratedDeriv 1 (bumpFn m))) atTop (𝓝 0) := by
    refine tendsto_weightedL1Norm_deriv_bumpFn_zero.congr fun m ↦ ?_
    simp only [pow_one, iteratedDeriv_one]
  have hlhs := hlhs_base.const_mul (C / (2 * (1 : ℝ)) ^ 1)
  rw [mul_zero] at hlhs
  rw [Metric.tendsto_atTop] at hrhs hlhs
  obtain ⟨M₁, hM₁⟩ := hlhs (1 / 6) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := hrhs (1 / 6) (by norm_num)
  set m : ℕ := max M₁ M₂
  have hl_lt : (C / (2 * (1 : ℝ)) ^ 1) *
      weightedL1Norm (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t)
        (iteratedDeriv 1 (bumpFn m)) < 1 / 6 := by
    have hd := hM₁ m (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (weightedL1Norm_nonneg _ _))] at hd
    exact hd
  have hr_gt : (1 / 6 : ℝ) < |gaussJacobiLobattoError 0 0 1 (bumpFn m)| := by
    have hd := hM₂ m (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hbest_le : bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t) 1
      (2 * 1 + 1 - 1) (iteratedDeriv 1 (bumpFn m)) ≤
      weightedL1Norm (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t)
        (iteratedDeriv 1 (bumpFn m)) :=
    (bestWeightedPolyError_le_weightedLpNorm
      (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t) 1 (2 * 1 + 1 - 1)
      (iteratedDeriv 1 (bumpFn m))).trans_eq (weightedLpNorm_one _ _)
  have hmul : (C / (2 * (1 : ℝ)) ^ 1) *
      bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t) 1
        (2 * 1 + 1 - 1) (iteratedDeriv 1 (bumpFn m)) ≤
      (C / (2 * (1 : ℝ)) ^ 1) *
        weightedL1Norm (fun t ↦ jacobiPhi t ^ 1 * jacobiWeight 0 0 t)
          (iteratedDeriv 1 (bumpFn m)) :=
    mul_le_mul_of_nonneg_left hbest_le (by positivity)
  exact ⟨bumpFn m, bumpFn_mem_sobolev (by norm_num) (by norm_num) le_rfl m,
    bumpFn_continuousOn m, (hmul.trans_lt hl_lt).trans hr_gt⟩

/-- Failure of the intermediate `r = 1` estimate combining `E_{2n+1}(f)_{w,1}` and
`E_{2n}(f')_{φw,1}` at `α = 0, β = 0, n = 1`. -/
theorem erratum_estimater1_bound :
    ∀ C > 0, ∀ C₁ > 0, ∃ f : ℝ → ℝ,
      MemWeightedSobolev (jacobiWeight 0 0) 1 1 f ∧
      ContinuousOn f (Set.Icc (-1) 1) ∧
      C * bestWeightedPolyError (jacobiWeight 0 0) 1 (2 * 1 + 1) f +
        (C₁ / 1) * bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1
          (2 * 1) (deriv f) < |gaussJacobiLobattoError 0 0 1 f| := by
  intro C hC C₁ hC₁
  have hrhs := tendsto_abs_err_legendre_one_bumpFn
  have hl1 : Tendsto (fun m : ℕ ↦ C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [weightedL1Norm_jacobiZero_bumpFn] using h0.const_mul C
  have hl2 : Tendsto (fun m : ℕ ↦ (C₁ / 1) *
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)))
      atTop (𝓝 0) := by
    simpa using tendsto_weightedL1Norm_deriv_bumpFn_zero.const_mul (C₁ / 1)
  have hlhs : Tendsto (fun m : ℕ ↦ C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m) +
      (C₁ / 1) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)))
      atTop (𝓝 0) := by
    simpa using hl1.add hl2
  rw [Metric.tendsto_atTop] at hrhs hlhs
  obtain ⟨M₁, hM₁⟩ := hlhs (1 / 6) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := hrhs (1 / 6) (by norm_num)
  set m : ℕ := max M₁ M₂
  have hl_lt : C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m) +
      (C₁ / 1) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)) <
      1 / 6 := by
    have hd := hM₁ m (le_max_left _ _)
    have hnn : 0 ≤ C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m) +
        (C₁ / 1) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)) :=
      add_nonneg (mul_nonneg hC.le (weightedL1Norm_nonneg _ _))
        (mul_nonneg (div_nonneg hC₁.le zero_le_one) (weightedL1Norm_nonneg _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  have hr_gt : (1 / 6 : ℝ) < |gaussJacobiLobattoError 0 0 1 (bumpFn m)| := by
    have hd := hM₂ m (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hle1 : bestWeightedPolyError (jacobiWeight 0 0) 1 (2 * 1 + 1) (bumpFn m) ≤
      weightedL1Norm (jacobiWeight 0 0) (bumpFn m) :=
    (bestWeightedPolyError_le_weightedLpNorm
      (jacobiWeight 0 0) 1 (2 * 1 + 1) (bumpFn m)).trans_eq (weightedLpNorm_one _ _)
  have hle2 : bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1
      (2 * 1) (deriv (bumpFn m)) ≤
      weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)) :=
    (bestWeightedPolyError_le_weightedLpNorm
      (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1 (2 * 1) (deriv (bumpFn m))).trans_eq
      (weightedLpNorm_one _ _)
  have hcomb : C * bestWeightedPolyError (jacobiWeight 0 0) 1 (2 * 1 + 1) (bumpFn m) +
      (C₁ / 1) * bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) 1
        (2 * 1) (deriv (bumpFn m)) ≤
      C * weightedL1Norm (jacobiWeight 0 0) (bumpFn m) +
        (C₁ / 1) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight 0 0 t) (deriv (bumpFn m)) :=
    add_le_add (mul_le_mul_of_nonneg_left hle1 hC.le)
      (mul_le_mul_of_nonneg_left hle2 (div_nonneg hC₁.le zero_le_one))
  exact ⟨bumpFn m, bumpFn_mem_sobolev (by norm_num) (by norm_num) le_rfl m,
    bumpFn_continuousOn m, (hcomb.trans_lt hl_lt).trans hr_gt⟩

private lemma weightedL1Norm_phi2_jacobiOneZero_bumpFn {m : ℕ} (hm : 2 ≤ m) :
    weightedL1Norm (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t)
      (iteratedDeriv 2 (bumpFn m)) =
      8 * ((m : ℝ) - 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  rw [weightedL1Norm_def]
  have heq : ∫ t in (-1 : ℝ)..1,
      |iteratedDeriv 2 (bumpFn m) t * (jacobiPhi t ^ 2 * jacobiWeight 1 0 t)| =
      ∫ t in (-1 : ℝ)..1, (2 * (m : ℝ) * ((m : ℝ) - 1)) *
        (((1 + t) / 2) ^ (m - 1) - 2 * ((1 + t) / 2) ^ m + ((1 + t) / 2) ^ (m + 1)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [iteratedDeriv_two_bumpFn hm, jacobiPhi_sq ht, jacobiWeight_one_zero]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h1t_nn : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
    have hprod_nn : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 4) * ((1 + t) / 2) ^ (m - 2) *
        ((1 - t ^ 2) * (1 - t)) := by
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg h1t_nn _)) ?_
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith)) (by norm_num)
      · exact mul_nonneg (by nlinarith [ht.1, ht.2]) (sub_nonneg.mpr ht.2)
    rw [abs_of_nonneg hprod_nn]
    have hpoly : (1 - t ^ 2) * (1 - t) = 8 * (((1 + t) / 2) - 2 * ((1 + t) / 2) ^ 2 +
        ((1 + t) / 2) ^ 3) := by ring
    rw [hpoly]
    have h_p1 : ((1 + t) / 2) ^ (m - 1) = ((1 + t) / 2) ^ (m - 2) * ((1 + t) / 2) := by
      nth_rw 1 [show m - 1 = (m - 2) + 1 by omega]
      rw [pow_succ]
    have h_p2 : ((1 + t) / 2) ^ m = ((1 + t) / 2) ^ (m - 2) * ((1 + t) / 2) ^ 2 := by
      nth_rw 1 [show m = (m - 2) + 2 by omega]
      rw [pow_add]
    have h_p3 : ((1 + t) / 2) ^ (m + 1) = ((1 + t) / 2) ^ (m - 2) * ((1 + t) / 2) ^ 3 := by
      nth_rw 1 [show m + 1 = (m - 2) + 3 by omega]
      rw [pow_add]
    rw [h_p1, h_p2, h_p3]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((1 + t) / 2) ^ (m - 1)) volume (-1) 1 :=
    (((continuous_const.add continuous_id).div_const 2).pow (m - 1)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * ((1 + t) / 2) ^ m) volume (-1) 1 :=
    ((((continuous_const.add continuous_id).div_const 2).pow m).const_mul 2).intervalIntegrable
      _ _
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ ((1 + t) / 2) ^ (m + 1)) volume (-1) 1 :=
    (((continuous_const.add continuous_id).div_const 2).pow (m + 1)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, integral_half_one_add_pow (m - 1),
    integral_half_one_add_pow m, integral_half_one_add_pow (m + 1)]
  have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  have hm_eq2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  rw [hm_eq, hm_eq2]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne']
  ring

private lemma gaussJacobiLobatto_one_zero_one_data :
    gaussJacobiLobattoNode 1 0 1 1 = -1 / 5 ∧
      gaussJacobiLobattoWeight 1 0 1 (Fin.last 2) = 1 / 9 := by
  constructor
  · have hev := eval_jacobiPoly_gaussJacobiLobattoNode_interior (α := 1) (β := 0)
      (by norm_num) (by norm_num) 1 0
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num, jacobiPoly_one] at hev
    simp only [eval_add, eval_mul, eval_C, eval_X] at hev
    change (2 + 1 + 2) / 2 * gaussJacobiLobattoNode 1 0 1 1 + (2 - 1) / 2 = 0 at hev
    linarith
  · rw [gaussJacobiLobattoWeight_last_eq_gamma (by norm_num) (by norm_num) 1]
    have hG2 : Real.Gamma 2 = 1 := by simp
    have hG3 : Real.Gamma 3 = 2 := by simp
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hG5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    push_cast
    norm_num [hG2, hG3, hG4, hG5]

private lemma tendsto_abs_err_one_zero_one_bumpFn :
    Tendsto (fun m : ℕ ↦ |gaussJacobiLobattoError 1 0 1 (bumpFn m)|) atTop (𝓝 (1 / 9 : ℝ)) := by
  obtain ⟨ht1_eq, hw2_eq⟩ := gaussJacobiLobatto_one_zero_one_data
  set w1 : ℝ := gaussJacobiLobattoWeight 1 0 1 1
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hI_lim : Tendsto (fun m : ℕ ↦ (4 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m : ℕ ↦ (4 : ℝ) * ((1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 2))))
        atTop (𝓝 0) := by
      simpa using ((h1.mul h2).const_mul (4 : ℝ))
    refine hmul.congr fun m ↦ ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm1, hm2]
  have hQ_lim : Tendsto (fun m : ℕ ↦ w1 * (2 / 5 : ℝ) ^ m + 1 / 9) atTop (𝓝 (1 / 9)) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 5)
      (by norm_num : (2 / 5 : ℝ) < 1)).const_mul w1
    simpa using h0.add tendsto_const_nhds
  have hlim : Tendsto (fun m : ℕ ↦ |(4 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) -
      (w1 * (2 / 5 : ℝ) ^ m + 1 / 9)|) atTop (𝓝 (1 / 9)) := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)] using (hI_lim.sub hQ_lim).abs
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨1, fun m hm ↦ ?_⟩
  rw [gaussJacobiLobattoError_def]
  have hint_eq : ∫ t in (-1 : ℝ)..1, jacobiWeight 1 0 t * bumpFn m t =
      4 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    have heq : ∫ t in (-1 : ℝ)..1, jacobiWeight 1 0 t * bumpFn m t =
        ∫ t in (-1 : ℝ)..1, 2 * (((1 + t) / 2) ^ m - ((1 + t) / 2) ^ (m + 1)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [jacobiWeight_one_zero, bumpFn_eq, pow_succ]
      ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((1 + t) / 2) ^ m) volume (-1) 1 :=
      (((continuous_const.add continuous_id).div_const 2).pow m).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ ((1 + t) / 2) ^ (m + 1)) volume (-1) 1 :=
      (((continuous_const.add continuous_id).div_const 2).pow (m + 1)).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      integral_half_one_add_pow m, integral_half_one_add_pow (m + 1)]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
    field_simp [hm1_pos.ne', hm2_pos.ne']
    ring
  have hsum_eq : ∑ j : Fin 3, gaussJacobiLobattoWeight 1 0 1 j *
      bumpFn m (gaussJacobiLobattoNode 1 0 1 j) = w1 * (2 / 5 : ℝ) ^ m + 1 / 9 := by
    rw [Fin.sum_univ_three]
    change gaussJacobiLobattoWeight 1 0 1 0 * bumpFn m (gaussJacobiLobattoNode 1 0 1 0) +
      w1 * bumpFn m (gaussJacobiLobattoNode 1 0 1 1) +
      gaussJacobiLobattoWeight 1 0 1 (Fin.last 2) *
        bumpFn m (gaussJacobiLobattoNode 1 0 1 (Fin.last 2)) = _
    rw [gaussJacobiLobattoNode_zero, ht1_eq, gaussJacobiLobattoNode_last, hw2_eq,
      bumpFn_eq, bumpFn_eq, bumpFn_eq]
    have h0 : ((1 + (-1 : ℝ)) / 2) ^ m = 0 := by
      simp [zero_pow (by omega : m ≠ 0)]
    have h1 : ((1 + (-1 / 5 : ℝ)) / 2) ^ m = (2 / 5 : ℝ) ^ m := by norm_num
    have h2 : ((1 + (1 : ℝ)) / 2) ^ m = 1 := by norm_num
    rw [h0, h1, h2]
    ring
  rw [hint_eq, hsum_eq]

/-- Failure of the quadrature error estimate at `r = 2 < 2α + 2` (`α = 1, β = 0, n = 1`) for
smooth polynomials in `W₂¹(w^{1,0})`. -/
theorem erratum_quadr_error_est_r2 :
    ∀ C > 0, ∃ f : ℝ → ℝ,
      MemWeightedSobolev (jacobiWeight 1 0) 1 2 f ∧
      ContinuousOn f (Set.Icc (-1) 1) ∧
      (C / (2 * (1 : ℝ)) ^ 2) *
        bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t) 1
          (2 * 1 + 1 - 2) (iteratedDeriv 2 f) <
        |gaussJacobiLobattoError 1 0 1 f| := by
  intro C hC
  have hrhs := tendsto_abs_err_one_zero_one_bumpFn
  have hnorm_lim : Tendsto (fun m : ℕ ↦
      (8 * ((m : ℝ) - 1)) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) atTop (𝓝 0) := by
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) - 1) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have heq : (fun m : ℕ ↦ ((m : ℝ) - 1) / ((m : ℝ) + 1)) =
          fun m : ℕ ↦ 1 - 2 / ((m : ℝ) + 1) := by
        ext m
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]; ring
      rw [heq]
      have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hprod : Tendsto (fun m : ℕ ↦
        8 * (((m : ℝ) - 1) / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using ((hratio.const_mul (8 : ℝ)).mul hinv)
    refine hprod.congr fun m ↦ ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm1, hm2]
  have hlhs := hnorm_lim.const_mul (C / (2 * (1 : ℝ)) ^ 2)
  rw [mul_zero] at hlhs
  rw [Metric.tendsto_atTop] at hrhs hlhs
  obtain ⟨M₁, hM₁⟩ := hlhs (1 / 18) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := hrhs (1 / 18) (by norm_num)
  set m : ℕ := max (max M₁ M₂) 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hl_lt : (C / (2 * (1 : ℝ)) ^ 2) *
      weightedL1Norm (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t)
        (iteratedDeriv 2 (bumpFn m)) < 1 / 18 := by
    rw [weightedL1Norm_phi2_jacobiOneZero_bumpFn hm2]
    have hd := hM₁ m (le_trans (le_max_left _ _) (le_max_left _ _))
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hnn : 0 ≤ (C / (2 * (1 : ℝ)) ^ 2) *
        (8 * ((m : ℝ) - 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
      refine mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  have hr_gt : (1 / 18 : ℝ) < |gaussJacobiLobattoError 1 0 1 (bumpFn m)| := by
    have hd := hM₂ m (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hbest_le : bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t) 1
      (2 * 1 + 1 - 2) (iteratedDeriv 2 (bumpFn m)) ≤
      weightedL1Norm (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t)
        (iteratedDeriv 2 (bumpFn m)) :=
    (bestWeightedPolyError_le_weightedLpNorm
      (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t) 1 (2 * 1 + 1 - 2)
      (iteratedDeriv 2 (bumpFn m))).trans_eq (weightedLpNorm_one _ _)
  have hmul : (C / (2 * (1 : ℝ)) ^ 2) *
      bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t) 1
        (2 * 1 + 1 - 2) (iteratedDeriv 2 (bumpFn m)) ≤
      (C / (2 * (1 : ℝ)) ^ 2) *
        weightedL1Norm (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t)
          (iteratedDeriv 2 (bumpFn m)) :=
    mul_le_mul_of_nonneg_left hbest_le (by positivity)
  exact ⟨bumpFn m, bumpFn_mem_sobolev (by norm_num) (by norm_num) (by omega) m,
    bumpFn_continuousOn m, (hmul.trans_lt hl_lt).trans hr_gt⟩

/-! ### (f) Symmetric left-endpoint threshold failure for `r < 2β + 2` -/

/-- Symmetric left-endpoint failure of the quadrature error estimate at `r = 2 < 2β + 2`
(`α = 0, β = 1, n = 1`, where `2α + 2 ≤ r` holds) for smooth functions in `W₂¹(w^{0,1})`. -/
theorem erratum_quadr_error_est_left_r2 :
    ∀ C > 0, ∃ f : ℝ → ℝ,
      MemWeightedSobolev (jacobiWeight 0 1) 1 2 f ∧
      ContinuousOn f (Set.Icc (-1) 1) ∧
      (C / (2 * (1 : ℝ)) ^ 2) *
        bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 0 1 t) 1
          (2 * 1 + 1 - 2) (iteratedDeriv 2 f) <
        |gaussJacobiLobattoError 0 1 1 f| := by
  intro C hC
  obtain ⟨f, hf_sob, hf_cont, hf_lt⟩ := erratum_quadr_error_est_r2 C hC
  set g : ℝ → ℝ := fun t ↦ f (-t)
  have hw01 (t : ℝ) : jacobiWeight 0 1 t = jacobiWeight 1 0 (-t) := by simp [jacobiWeight_def]
  have hd2 : iteratedDeriv 2 g = fun t ↦ iteratedDeriv 2 f (-t) := by
    ext t; simp [g, iteratedDeriv_comp_neg]
  have hg_sob : MemWeightedSobolev (jacobiWeight 0 1) 1 2 g := by
    rw [memWeightedSobolev_iff]
    refine ⟨by omega, ?_, hf_sob.contDiffOn.comp contDiff_neg.contDiffOn
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩), ?_, ?_⟩
    · rw [← memWeightedL1_iff_memWeightedLp_one, memWeightedL1_iff]
      simpa [g, hw01] using ((memWeightedL1_iff _ _).mp hf_sob.memWeightedL1).symm.comp_sub_left 0
    · rw [show iteratedDeriv (2 - 1) g = -(fun t ↦ iteratedDeriv (2 - 1) f (-t)) by
        ext t; simp [g, iteratedDeriv_comp_neg]]
      exact hf_sob.acOnOpenUnitInterval.comp_neg.neg
    · rw [← memWeightedL1_iff_memWeightedLp_one, memWeightedL1_iff, hd2]
      have hf2 := (memWeightedL1_iff _ _).mp
        ((memWeightedL1_iff_memWeightedLp_one _ _).mpr hf_sob.memWeightedLp_iteratedDeriv)
      simpa [hw01, jacobiPhi_neg] using hf2.symm.comp_sub_left 0
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) :=
    hf_cont.comp continuous_neg.continuousOn (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hbest : bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 0 1 t) 1
      (2 * 1 + 1 - 2) (iteratedDeriv 2 g) ≤
      bestWeightedPolyError (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 1 0 t) 1
        (2 * 1 + 1 - 2) (iteratedDeriv 2 f) := by
    rw [le_bestWeightedPolyError_iff]
    intro P hP
    have hdeg : (P.comp (-X)).natDegree ≤ 2 * 1 + 1 - 2 := by
      simpa using natDegree_comp_le.trans (by simpa using hP)
    refine (bestWeightedPolyError_le_weightedLpNorm_sub hdeg).trans_eq ?_
    rw [weightedLpNorm_one, weightedLpNorm_one, weightedL1Norm_def, weightedL1Norm_def, hd2]
    have hint := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (f := fun u ↦ |(iteratedDeriv 2 f u - P.eval u) * (jacobiPhi u ^ 2 * jacobiWeight 1 0 u)|)
    simpa [hw01, jacobiPhi_neg] using hint
  have herr : gaussJacobiLobattoError 0 1 1 g = gaussJacobiLobattoError 1 0 1 f := by
    rw [gaussJacobiLobattoError_def, gaussJacobiLobattoError_def]
    congr 1
    · have hint := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (f := fun u ↦ jacobiWeight 1 0 u * f u)
      simpa [g, hw01] using hint
    · have hw := gaussJacobiLobattoWeight_eq_rev (α := 0) (β := 1) (by norm_num) (by norm_num) 1
      have hn := gaussJacobiLobattoNode_eq_neg_rev (α := 0) (β := 1) (by norm_num) (by norm_num) 1
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [g, hw, hn, neg_neg]
      rw [show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
        show (2 : Fin 3).rev = 0 from rfl]
      ring
  refine ⟨g, hg_sob, hg_cont, ?_⟩
  rw [herr]
  exact (mul_le_mul_of_nonneg_left hbest (by positivity)).trans_lt hf_lt

/-! ### (g) Favard inequality weight and integrability conditions -/

private def favardGapWeight (t : ℝ) : ℝ := if |t| < 1 / 2 then 0 else 1

private def favardRampDeriv (t : ℝ) : ℝ := max 0 (3 - 12 * t ^ 2)

private def favardRampFn (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, favardRampDeriv s

private lemma eval_eq_linear_of_natDegree_le_one {P : ℝ[X]} (hP : P.natDegree ≤ 1) (t : ℝ) :
    P.eval t = P.coeff 1 * t + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hP (by norm_num : 1 < 2)),
    Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Failure of the weighted Favard inequality for general nonnegative bounded measurable
integrable weights: for a weight vanishing on `(-1 / 2, 1 / 2)` and a smooth ramp constant outside
`(-1 / 2, 1 / 2)`, `E₀(f')_{φw,1} = 0` while `E₁(f)_{w,1} > 0`. -/
theorem erratum_favard_general_weight :
    ∃ w f : ℝ → ℝ,
      Measurable w ∧ (∀ t, 0 ≤ w t) ∧ MemWeightedL1 w (fun _ ↦ 1) ∧
      MemWeightedSobolev w 1 1 f ∧ ContinuousOn f (Set.Icc (-1) 1) ∧
      bestWeightedPolyError (fun t ↦ jacobiPhi t * w t) 1 (1 - 1) (deriv f) = 0 ∧
      0 < bestWeightedPolyError w 1 1 f ∧ ∀ C : ℝ, (C / 1) *
        bestWeightedPolyError (fun t ↦ jacobiPhi t * w t) 1 (1 - 1) (deriv f) <
        bestWeightedPolyError w 1 1 f := by
  have hw_meas : Measurable favardGapWeight := Measurable.ite
    (isOpen_lt continuous_abs continuous_const).measurableSet measurable_const measurable_const
  have hw_nn (t : ℝ) : 0 ≤ favardGapWeight t := by dsimp [favardGapWeight]; split_ifs <;> norm_num
  have hw_le (t : ℝ) : |favardGapWeight t| ≤ 1 := by dsimp [favardGapWeight]; split_ifs <;> norm_num
  have hmem_of_cont {h : ℝ → ℝ} (hh : Continuous h) : MemWeightedL1 favardGapWeight h := by
    rw [memWeightedL1_iff_integrableOn]
    refine hh.abs.integrableOn_Ioc.mono' (hh.measurable.mul hw_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hw_le t)
  have hg_cont : Continuous favardRampDeriv :=
    continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
  have hf_hasDeriv (t : ℝ) : HasDerivAt favardRampFn (favardRampDeriv t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hf_deriv : deriv favardRampFn = favardRampDeriv := funext fun t ↦ (hf_hasDeriv t).deriv
  have hf_cont : Continuous favardRampFn :=
    (show Differentiable ℝ favardRampFn from fun t ↦ (hf_hasDeriv t).differentiableAt).continuous
  have hf_prod_zero (t : ℝ) : deriv favardRampFn t * (jacobiPhi t * favardGapWeight t) = 0 := by
    rw [hf_deriv]; dsimp [favardRampDeriv, favardGapWeight]
    split_ifs with h
    · ring
    · have hsq : 1 / 4 ≤ t ^ 2 := by nlinarith [not_lt.mp h, sq_abs t, abs_nonneg t]
      rw [max_eq_left (by linarith)]; ring
  have hf_sob : MemWeightedSobolev favardGapWeight 1 1 favardRampFn := by
    rw [memWeightedSobolev_one_iff]
    refine ⟨(hmem_of_cont hf_cont).memWeightedLp_one,
      ContinuousOn.acOnOpenUnitInterval_of_hasDerivAt hf_cont.continuousOn
        (fun t _ ↦ hf_hasDeriv t) (fun a b _ _ _ ↦ hg_cont.intervalIntegrable a b), ?_⟩
    rw [← memWeightedL1_iff_memWeightedLp_one, memWeightedL1_iff]; simp [hf_prod_zero]
  have hbest_deriv : bestWeightedPolyError
      (fun t ↦ jacobiPhi t * favardGapWeight t) 1 (1 - 1) (deriv favardRampFn) = 0 :=
    le_antisymm ((bestWeightedPolyError_le_weightedLpNorm _ _ _ _).trans
      (by rw [weightedLpNorm_one, weightedL1Norm_def]; simp [hf_prod_zero]))
      (bestWeightedPolyError_nonneg _ _ _ _)
  have hf_ge {t : ℝ} (ht : 1 / 2 ≤ t) : favardRampFn t = 1 := by
    dsimp [favardRampFn]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) t)]
    have h1 : ∫ s in (0 : ℝ)..(1 / 2), favardRampDeriv s = 1 := by
      let R : ℝ[X] := C 3 * X - C 4 * X ^ 3
      rw [intervalIntegral.integral_congr (g := fun s ↦ 3 - 12 * s ^ 2) fun s hs ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hs; exact max_eq_right (by nlinarith [hs.1, hs.2]),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ R.eval x)
          (f' := fun s ↦ 3 - 12 * s ^ 2)
          (fun s _ ↦ (R.hasDerivAt s).congr_deriv (by simp [R]; ring))
          ((by fun_prop : Continuous fun s : ℝ ↦ 3 - 12 * s ^ 2).intervalIntegrable _ _)]
      simp [R]; norm_num
    have h2 : ∫ s in (1 / 2 : ℝ)..t, favardRampDeriv s = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; exact max_eq_left (by nlinarith [hs.1])).trans
        intervalIntegral.integral_zero
    linarith
  have hf_odd (t : ℝ) : favardRampFn (-t) = -favardRampFn t := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (f := favardRampDeriv)
    rw [show (fun s : ℝ ↦ favardRampDeriv (-s)) = favardRampDeriv by ext s; simp [favardRampDeriv],
      neg_zero] at h
    dsimp [favardRampFn]; rw [intervalIntegral.integral_symm (-t) 0, ← h]
  have hbest_ge : (1 / 160 : ℝ) ≤ bestWeightedPolyError favardGapWeight 1 1 favardRampFn := by
    rw [le_bestWeightedPolyError_iff]; intro P hP
    rw [weightedLpNorm_one, weightedL1Norm_def]
    set a : ℝ := P.coeff 1; set b : ℝ := P.coeff 0
    have hPeval := eval_eq_linear_of_natDegree_le_one hP
    set G : ℝ → ℝ := fun t ↦ |(favardRampFn t - P.eval t) * favardGapWeight t|
    have hG_int : IntervalIntegrable G volume (-1) 1 :=
      (hmem_of_cont (hf_cont.sub P.continuous)).intervalIntegrable_abs
    have hlow (u v : ℝ) (hu : -1 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
        (hpt : ∀ t ∈ Icc u v, (1 / 20 : ℝ) ≤ G t) :
        (1 / 20 : ℝ) * (v - u) ≤ ∫ t in (-1 : ℝ)..1, G t := by
      have hG_uv : IntervalIntegrable G volume u v := hG_int.mono_set (by
        rw [Set.uIcc_of_le huv, Set.uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hu hv)
      have hc : ∫ _ in u..v, (1 / 20 : ℝ) = (1 / 20 : ℝ) * (v - u) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact (hc ▸ intervalIntegral.integral_mono_on huv intervalIntegrable_const hG_uv hpt).trans
        (intervalIntegral.integral_mono_interval hu huv hv
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hG_int)
    have hG_pos {t : ℝ} (ht : 1 / 2 ≤ t) : G t = |1 - (a * t + b)| := by
      dsimp [G, favardGapWeight]; rw [hf_ge ht, ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr (le_trans ht (le_abs_self t))), hPeval, mul_one]
    have hG_neg {t : ℝ} (ht : t ≤ -1 / 2) : G t = |-1 - (a * t + b)| := by
      have hnt : 1 / 2 ≤ -t := by linarith
      have hf1 : favardRampFn t = -1 := by rw [← neg_neg t, hf_odd, hf_ge hnt]
      dsimp [G, favardGapWeight]; rw [hf1, ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr (le_trans hnt (neg_le_abs t))), hPeval, mul_one]
    rcases le_total a (6 / 5) with ha | ha <;> rcases le_total b 0 with hb | hb
    · exact (hlow (1 / 2) (5 / 8) (by norm_num) (by norm_num) (by norm_num) fun t ht ↦ by
        rw [hG_pos ht.1]
        exact (show (1 / 20 : ℝ) ≤ 1 - (a * t + b) by nlinarith [ht.1, ht.2]).trans
          (le_abs_self _)).trans' (by norm_num)
    · exact (hlow (-5 / 8) (-1 / 2) (by norm_num) (by norm_num) (by norm_num) fun t ht ↦ by
        rw [hG_neg ht.2]
        exact (show (1 / 20 : ℝ) ≤ a * t + b + 1 by nlinarith [ht.1, ht.2]).trans
          (by linarith [neg_le_abs (-1 - (a * t + b))])).trans' (by norm_num)
    · exact (hlow (-1) (-7 / 8) le_rfl (by norm_num) (by norm_num) fun t ht ↦ by
        rw [hG_neg (by linarith [ht.2])]
        exact (show (1 / 20 : ℝ) ≤ -1 - (a * t + b) by nlinarith [ht.1, ht.2]).trans
          (le_abs_self _)).trans' (by norm_num)
    · exact (hlow (7 / 8) 1 (by norm_num) (by norm_num) le_rfl fun t ht ↦ by
        rw [hG_pos (by linarith [ht.1])]
        exact (show (1 / 20 : ℝ) ≤ a * t + b - 1 by nlinarith [ht.1, ht.2]).trans
          (by linarith [neg_le_abs (1 - (a * t + b))])).trans' (by norm_num)
  have hbest_pos : 0 < bestWeightedPolyError favardGapWeight 1 1 favardRampFn :=
    lt_of_lt_of_le (by norm_num) hbest_ge
  refine ⟨favardGapWeight, favardRampFn, hw_meas, hw_nn, hmem_of_cont continuous_const,
    hf_sob, hf_cont.continuousOn, hbest_deriv, hbest_pos, fun C ↦ ?_⟩
  rw [hbest_deriv, mul_zero]; exact hbest_pos

/-- For `α = -1 / 2 > -1`, `β = 0 > -1`, and `p = 2 ≥ 1`, constant polynomials fail to belong to
`L²_{w^{α,β}}`, showing that polynomial approximation in `L^p_{w^{α,β}}` requires `p * α > -1`
and `p * β > -1`. -/
theorem erratum_favard_jacobi_lp_nonintegrable :
    (-1 : ℝ) < -1 / 2 ∧ (-1 : ℝ) < 0 ∧ (1 : ℝ) ≤ 2 ∧
    ¬ MemWeightedLp (jacobiWeight (-1 / 2) 0) 2 (fun t ↦ (1 : ℝ[X]).eval t) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hmem ↦ ?_⟩
  have hint := ((memWeightedLp_iff _ _ _).mp hmem).2.2
  have hcongr : IntervalIntegrable (fun t : ℝ ↦ -(t - 1)⁻¹) volume (-1) 1 := by
    refine hint.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp [jacobiWeight_def]
    · have hpos : 0 < 1 - t := sub_pos.mpr ht_lt
      simp only [eval_one, one_mul, jacobiWeight_def, Real.rpow_zero, mul_one]
      rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
        show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one,
        show 1 - t = -(t - 1) by ring, inv_neg]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t - 1)⁻¹) volume (-1) 1 :=
    hcongr.neg.congr fun _ _ ↦ neg_neg _
  rw [intervalIntegrable_sub_inv_iff, Set.uIcc_of_le (by norm_num)] at hint2
  exact hint2.elim (by norm_num) fun h2 ↦ h2 ⟨by norm_num, le_rfl⟩

end Papers.arxiv_2201_08454
end
