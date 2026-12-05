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
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiLobatto
public import Papers.arxiv_2201_08454.WeightBounds

import PaperLib.Analysis.Approximation.WeightedJacobiL1.ContinuousTrace
import PaperLib.Analysis.Approximation.WeightedJacobiL1.EndpointTrace
import PaperLib.Analysis.Approximation.WeightedJacobiL1.Favard
import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.WeightBounds
import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.ZeroWeightBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Jacobi Favard Inequalities and Gauss–Jacobi–Lobatto Quadrature Error Estimates

Formalizes the Section 2.2 weighted Jacobi Favard inequalities (`\eqref{Favard1}`,
`\eqref{Favard}`) and the Section 3 weighted $L^1$ Sobolev quadrature error estimate
(, Theorem 3.2) of Concetta Laurita, *"An error estimate for the
Gauss-Jacobi-Lobatto quadrature rule"*, `arXiv:2201.08454v1`
(`Laurita.tex`), proved under standard Lean axioms.

## Main declarations

* **Section 2.2 Favard inequalities**:
  `jacobi_favard_step`, `jacobi_favard_iterated`.
* **Section 3 nodal sum and Mastroianni–Russo derivative bounds**:
  `lobatto_interior_factor_equiv`, `lobatto_interval_endpoint_abs_le`,
  `lobatto_interior_nodal_sum_bound`, `memWeightedSobolev_one_of_memWeightedSobolev`,
  `lobatto_nodal_sum_bound_repaired`, `lobatto_nodal_sum_bound_r1`,
  `mastroianni_russo_derivative_bound`, `mastroianni_russo_iteratedDeriv_bound`.
* **Section 3 quadrature error estimates**:
  `quadr_error_estimate_r1`, `quadr_error_estimate`, `quadr_error_estimate_canonical_trace`.
* **Intended-domain concrete witness**:
  `quadr_error_estimate_rpow_witness`.

## Source correspondence

* `Laurita.tex`:
  - `\eqref{Favard1}` (`Laurita.tex:205-207`, repaired with `-1 < p * α`, `-1 < p * β`,
    `1 ≤ n`): `jacobi_favard_step`.
  - `\eqref{Favard}` (`Laurita.tex:209-211`, repaired with `-1 < p * α`, `-1 < p * β`,
    `r ≤ n`): `jacobi_favard_iterated`.
  - `\eqref{tilde1menox}` (`Laurita.tex:353`, repaired for interior intervals `[t_k, t_{k+1}]`):
    `lobatto_interior_factor_equiv`.
  - Endpoint absolute value bound (`Laurita.tex:342`): `lobatto_interval_endpoint_abs_le`.
  - Interior nodal sum estimate (`Laurita.tex:333-366`): `lobatto_interior_nodal_sum_bound`.
  - `\eqref{firstinequality}` (`Laurita.tex:331`, repaired with trace thresholds `2 * α + 2 ≤ r`
    and `2 * β + 2 ≤ r`, and `ContinuousOn` on `[-1, 1]`): `lobatto_nodal_sum_bound_repaired`,
    `lobatto_nodal_sum_bound_r1`.
  - Mastroianni–Russo derivative estimate (`Laurita.tex:375`):
    `mastroianni_russo_derivative_bound`, `mastroianni_russo_iteratedDeriv_bound`.
  - `\eqref{estimater1}` (`Laurita.tex:384`, repaired with `2 * α + 2 ≤ 1`, `2 * β + 2 ≤ 1`,
    `1 ≤ n`): `quadr_error_estimate_r1`.
  - Theorem 3.2 (, `\eqref{QuadrErrorEst}`, `Laurita.tex:321-387`,
    repaired with `2 * α + 2 ≤ r`, `2 * β + 2 ≤ r`, `1 ≤ n`, `r ≤ 2 * n + 1`, and continuity
    on `[-1, 1]` / canonical continuous trace): `quadr_error_estimate`,
    `quadr_error_estimate_canonical_trace`.

## Formalization Notes

* **Favard weight and integrability hypotheses (`Laurita.tex:204-212`)**:
  `\eqref{Favard1}` and `\eqref{Favard}` fail for general weights vanishing on a subinterval and
  require `-1 < p * α` and `-1 < p * β` for polynomials to lie in `L^p_{w^{α,β}}` (refuted in
  `ErrataWitnesses.lean`), alongside the natural index-domain bounds `1 ≤ n` and `r ≤ n`.
* **Boundary factor equivalence and outer step bounds (`Laurita.tex:351-359`)**:
  `1 ± t_k ∼ 1 ± t` and `Δt_0, Δt_n ∼ √(1 - t²) / n` fail near `t = ∓1` on `[t_0, t_1]` and
  `[t_n, t_{n+1}]` (refuted in `ErrataWitnesses.lean`). The interior equivalence
  `lobatto_interior_factor_equiv` holds on `[t_k, t_{k+1}]` for `1 ≤ k < n`, while the endpoint
  nodes `t_0 = -1` and `t_{n+1} = 1` are handled via the weighted Sobolev endpoint trace
  inequalities whenever `2 * α + 2 ≤ r` and `2 * β + 2 ≤ r`.
* **Endpoint trace and boundary continuity conditions in Theorem 3.2 (`Laurita.tex:321-387`)**:
  `\eqref{firstinequality}`, `\eqref{estimater1}`, and `\eqref{QuadrErrorEst}` require
  `2 * α + 2 ≤ r`, `2 * β + 2 ≤ r`, and a continuous representative on `[-1, 1]` (counterexamples
  in `ErrataWitnesses.lean`), together with the natural domain guards `1 ≤ n` and `r ≤ 2 * n + 1`.

## References

* C. Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  `arXiv:2201.08454v1` (2022).
* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* G. Mastroianni and M. G. Russo, *Weighted Marcinkiewicz inequalities and boundedness of the
  Lagrange operator*, Constr. Approx. **32** (2010), 217–246.
-/

public section
noncomputable section

open Filter MeasureTheory PaperLib.Polynomial Polynomial Set
open scoped BigOperators Finset Nat Real Topology

namespace Papers.arxiv_2201_08454

/-! ### Section 2.2: Repaired Weighted Jacobi Favard Inequalities -/

/-- Single-step weighted Jacobi Favard inequality in `L^p_{w^{α,β}}` for `1 ≤ p`,
`-1 < p * α`, `-1 < p * β`, `n ≥ 1`, and `f ∈ W_1^p(w^{α,β})`. -/
theorem jacobi_favard_step {α β p : ℝ} (hp : 1 ≤ p) (hα : -1 < p * α) (hβ : -1 < p * β) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) p 1 f →
      bestWeightedPolyError (jacobiWeight α β) p n f ≤
        C / (n : ℝ) * bestWeightedPolyError
          (fun t ↦ jacobiPhi t * jacobiWeight α β t) p (n - 1) (deriv f) :=
  exists_pos_bestWeightedPolyError_favard_step hp hα hβ

/-- Iterated weighted Jacobi Favard inequality of order `r ≥ 1` in `L^p_{w^{α,β}}` for
`1 ≤ p`, `-1 < p * α`, `-1 < p * β`, `n ≥ r`, and `f ∈ W_r^p(w^{α,β})`. -/
theorem jacobi_favard_iterated {α β p : ℝ} (hp : 1 ≤ p) (hα : -1 < p * α) (hβ : -1 < p * β)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ}, r ≤ n → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) p r f →
      bestWeightedPolyError (jacobiWeight α β) p n f ≤
        C / (n : ℝ) ^ r * bestWeightedPolyError
          (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) p (n - r) (iteratedDeriv r f) :=
  exists_pos_bestWeightedPolyError_favard_iterated hp hα hβ r hr

/-! ### Section 3: Interior Factor Equivalence and Nodal Sum Estimates -/

/-- Uniform two-sided equivalence on every interior Gauss–Jacobi–Lobatto subinterval
`[t_k, t_{k+1}]` (`n ≥ 2`, `1 ≤ k < n`): `1 - t`, `1 + t`, `w^{α,β}(t)` at both endpoints `t_k`
and `t_{k+1}`, and mesh spacing `Δt_k ≍ φ(t) / n`. -/
theorem lobatto_interior_factor_equiv {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ hk : k < n,
      ∀ t ∈ Icc (gaussJacobiLobattoNode α β n ⟨k, by omega⟩)
          (gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩),
        (c * (1 - t) ≤ 1 - gaussJacobiLobattoNode α β n ⟨k, by omega⟩ ∧
          1 - gaussJacobiLobattoNode α β n ⟨k, by omega⟩ ≤ C * (1 - t)) ∧
        (c * (1 + t) ≤ 1 + gaussJacobiLobattoNode α β n ⟨k, by omega⟩ ∧
          1 + gaussJacobiLobattoNode α β n ⟨k, by omega⟩ ≤ C * (1 + t)) ∧
        (c * jacobiWeight α β t ≤
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩) ∧
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩) ≤
            C * jacobiWeight α β t) ∧
        (c * jacobiWeight α β t ≤
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩) ∧
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩) ≤
            C * jacobiWeight α β t) ∧
        (c * jacobiPhi t / (n : ℝ) ≤ lobattoDelta α β n ⟨k, by omega⟩ ∧
          lobattoDelta α β n ⟨k, by omega⟩ ≤ C * jacobiPhi t / (n : ℝ)) := by
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  obtain ⟨c₁, hc₁, C₁, hC₁, hsub⟩ := exists_pos_one_sub_jacobiZero_equiv hα1 hβ1
  obtain ⟨c₂, hc₂, C₂, hC₂, hadd⟩ := exists_pos_one_add_jacobiZero_equiv hα1 hβ1
  obtain ⟨c₃, hc₃, C₃, hC₃, hwt⟩ := exists_pos_jacobiWeight_equiv_on_jacobiZero_Icc hα1 hβ1 α β
  obtain ⟨c₄, hc₄, C₄, hC₄, hdel⟩ := exists_pos_jacobiZero_succ_sub_bounds hα1 hβ1
  let c : ℝ := min (min c₁ c₂) (min c₃ c₄)
  let C : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  have hC : 0 < C := lt_of_lt_of_le hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c, hc, C, hC, fun n hn k hk1 hkn t ht ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  let j : Fin n := ⟨k - 1, by omega⟩
  have hj : j.val + 1 < n := by dsimp [j]; omega
  have hnode_k : gaussJacobiLobattoNode α β n ⟨k, by omega⟩ =
      jacobiZero (α + 1) (β + 1) n j := by
    rw [gaussJacobiLobattoNode_interior α β (by dsimp; omega) (by dsimp; omega)]
  have hnode_k1 : gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩ =
      jacobiZero (α + 1) (β + 1) n ⟨j.val + 1, hj⟩ := by
    rw [gaussJacobiLobattoNode_interior α β (by dsimp; omega) (by dsimp; omega)]
    congr 1; ext; dsimp [j]; omega
  have hdel_eq : lobattoDelta α β n ⟨k, by omega⟩ =
      jacobiZero (α + 1) (β + 1) n ⟨j.val + 1, hj⟩ - jacobiZero (α + 1) (β + 1) n j := by
    rw [lobattoDelta_apply]
    change gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩ -
      gaussJacobiLobattoNode α β n ⟨k, by omega⟩ = _
    rw [hnode_k, hnode_k1]
  have ht' : t ∈ Icc (jacobiZero (α + 1) (β + 1) n j)
      (jacobiZero (α + 1) (β + 1) n ⟨j.val + 1, hj⟩) := by
    rwa [← hnode_k, ← hnode_k1]
  have hj_mem := jacobiZero_mem_Ioo hα1 hβ1 n j
  have hj1_mem := jacobiZero_mem_Ioo hα1 hβ1 n ⟨j.val + 1, hj⟩
  have ht_Ioo : t ∈ Ioo (-1 : ℝ) 1 := ⟨hj_mem.1.trans_le ht'.1, ht'.2.trans_lt hj1_mem.2⟩
  have h1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_Ioo.2.le
  have h1pt_nn : 0 ≤ 1 + t := by linarith [ht_Ioo.1]
  have hw_nn : 0 ≤ jacobiWeight α β t := jacobiWeight_nonneg α β (Ioo_subset_Icc_self ht_Ioo)
  have hphi_nn : 0 ≤ jacobiPhi t / (n : ℝ) := div_nonneg (jacobiPhi_nonneg t) (Nat.cast_nonneg n)
  obtain ⟨hs1, hs2, _, _⟩ := hsub n hn1 j hj t ht'
  obtain ⟨ha1, ha2, _, _⟩ := hadd n hn1 j hj t ht'
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hwt n hn1 j hj t ht'
  obtain ⟨hd1, hd2⟩ := hdel n hn1 j hj t ht'
  have hc1 : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC4 : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  rw [hnode_k, hnode_k1, hdel_eq, jacobiPhi_def]
  refine ⟨⟨(mul_le_mul_of_nonneg_right hc1 h1mt_nn).trans hs1,
      hs2.trans (mul_le_mul_of_nonneg_right hC1 h1mt_nn)⟩,
    ⟨(mul_le_mul_of_nonneg_right hc2 h1pt_nn).trans ha1,
      ha2.trans (mul_le_mul_of_nonneg_right hC2 h1pt_nn)⟩,
    ⟨(mul_le_mul_of_nonneg_right hc3 hw_nn).trans hw1,
      hw2.trans (mul_le_mul_of_nonneg_right hC3 hw_nn)⟩,
    ⟨(mul_le_mul_of_nonneg_right hc3 hw_nn).trans hw3,
      hw4.trans (mul_le_mul_of_nonneg_right hC3 hw_nn)⟩,
    ⟨?_, ?_⟩⟩
  · refine le_trans ?_ hd1
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hc4 (by rw [← jacobiPhi_def]; exact hphi_nn)
  · refine hd2.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hC4 (by rw [← jacobiPhi_def]; exact hphi_nn)

/-- Endpoint absolute value bound on `[a, b]` for an absolutely continuous function:
both `(b - a) * |g a|` and `(b - a) * |g b|` are bounded by
`(∫ t in a..b, |g t|) + (b - a) * ∫ t in a..b, |deriv g t|`. -/
theorem lobatto_interval_endpoint_abs_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    (b - a) * |g a| ≤ (∫ t in a..b, |g t|) + (b - a) * ∫ t in a..b, |deriv g t| ∧
    (b - a) * |g b| ≤ (∫ t in a..b, |g t|) + (b - a) * ∫ t in a..b, |deriv g t| := by
  have hg_cont : ContinuousOn (fun t ↦ |g t|) (uIcc a b) := hg.continuousOn.abs
  have hint_g : IntervalIntegrable (fun t ↦ |g t|) volume a b := hg_cont.intervalIntegrable
  have hint_dg : IntervalIntegrable (fun t ↦ |deriv g t|) volume a b :=
    hg.intervalIntegrable_deriv.abs
  set J : ℝ := ∫ s in a..b, |deriv g s|
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  have hae_nn : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc a b)), 0 ≤ |deriv g s| :=
    Eventually.of_forall fun _ ↦ abs_nonneg _
  have hpt_a : ∀ t ∈ Icc a b, |g a| ≤ |g t| + J := fun t ht ↦ by
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2
    have hftc := (hg.mono hsub).integral_deriv_eq_sub
    have h1 : |g a| ≤ |g t| + |g t - g a| := by
      calc |g a| = |g t + (g a - g t)| := by ring_nf
        _ ≤ |g t| + |g a - g t| := abs_add_le _ _
        _ = |g t| + |g t - g a| := by rw [abs_sub_comm]
    have h2 : |g t - g a| ≤ ∫ s in a..t, |deriv g s| := by
      rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs ht.1
    have h3 : ∫ s in a..t, |deriv g s| ≤ J :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hae_nn hint_dg
    linarith
  have hpt_b : ∀ t ∈ Icc a b, |g b| ≤ |g t| + J := fun t ht ↦ by
    have hsub : uIcc t b ⊆ uIcc a b := by
      rw [uIcc_of_le ht.2, uIcc_of_le hab]; exact Icc_subset_Icc ht.1 le_rfl
    have hftc := (hg.mono hsub).integral_deriv_eq_sub
    have h1 : |g b| ≤ |g t| + |g b - g t| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (g t) (g b - g t)
    have h2 : |g b - g t| ≤ ∫ s in t..b, |deriv g s| := by
      rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs ht.2
    have h3 : ∫ s in t..b, |deriv g s| ≤ J :=
      intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl hae_nn hint_dg
    linarith
  have hint_rhs : IntervalIntegrable (fun t ↦ |g t| + J) volume a b :=
    hint_g.add intervalIntegrable_const
  have hrhs_eq : ∫ t in a..b, (|g t| + J) = (∫ t in a..b, |g t|) + (b - a) * J := by
    rw [intervalIntegral.integral_add hint_g intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_rhs hpt_a
    rw [intervalIntegral.integral_const, smul_eq_mul, hrhs_eq] at hmono
    exact hmono
  · have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_rhs hpt_b
    rw [intervalIntegral.integral_const, smul_eq_mul, hrhs_eq] at hmono
    exact hmono

private lemma interior_subinterval_weighted_bound {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {C_f : ℝ} (hCf_pos : 0 < C_f)
    (hfac : ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ hk : k < n,
      ∀ t ∈ Icc (gaussJacobiLobattoNode α β n ⟨k, by omega⟩)
          (gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩),
        jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩) ≤
            C_f * jacobiWeight α β t ∧
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩) ≤
            C_f * jacobiWeight α β t ∧
          lobattoDelta α β n ⟨k, by omega⟩ ≤ C_f * jacobiPhi t / (n : ℝ))
    {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {g : ℝ → ℝ}
    (hg_l1 : MemWeightedL1 (jacobiWeight α β) g) (hg_ac : ACOnOpenUnitInterval g)
    (hg'_l1 : MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) :
    let tk := gaussJacobiLobattoNode α β n ⟨k, by omega⟩
    let tk1 := gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩
    let rhs := max C_f (C_f ^ 2) *
      ((∫ t in tk..tk1, |g t * jacobiWeight α β t|) +
        (1 / (n : ℝ)) * ∫ t in tk..tk1, |deriv g t * (jacobiPhi t * jacobiWeight α β t)|)
    lobattoDelta α β n ⟨k, by omega⟩ * jacobiWeight α β tk * |g tk| ≤ rhs ∧
      lobattoDelta α β n ⟨k, by omega⟩ * jacobiWeight α β tk1 * |g tk1| ≤ rhs := by
  intro tk tk1 rhs
  let m0 : Fin n := ⟨k - 1, by omega⟩
  let m1 : Fin n := ⟨k, hkn⟩
  have hm0_eq : m0.castSucc.succ = (⟨k, by omega⟩ : Fin (n + 2)) := by ext; dsimp [m0]; omega
  have hm1_eq : m1.castSucc.succ = (⟨k + 1, by omega⟩ : Fin (n + 2)) := by ext; dsimp [m1]
  have htk_Ioo : tk ∈ Ioo (-1 : ℝ) 1 := by
    change gaussJacobiLobattoNode α β n ⟨k, by omega⟩ ∈ _
    rw [← hm0_eq]; exact gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n m0
  have htk1_Ioo : tk1 ∈ Ioo (-1 : ℝ) 1 := by
    change gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩ ∈ _
    rw [← hm1_eq]; exact gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n m1
  have hlt : tk < tk1 := strictMono_gaussJacobiLobattoNode hα hβ n (by change k < k + 1; omega)
  have hdel_eq : lobattoDelta α β n ⟨k, by omega⟩ = tk1 - tk := by
    rw [lobattoDelta_apply]; rfl
  have hg_ac_sub : AbsolutelyContinuousOnInterval g tk tk1 :=
    hg_ac tk tk1 htk_Ioo.1 hlt.le htk1_Ioo.2
  obtain ⟨hend_a, hend_b⟩ := lobatto_interval_endpoint_abs_le hlt.le hg_ac_sub
  have hint_g : IntervalIntegrable (fun t ↦ |g t|) volume tk tk1 :=
    hg_ac_sub.continuousOn.abs.intervalIntegrable
  have hint_dg : IntervalIntegrable (fun t ↦ |deriv g t|) volume tk tk1 :=
    hg_ac_sub.intervalIntegrable_deriv.abs
  have hsub_uIcc : uIcc tk tk1 ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hlt.le, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc htk_Ioo.1.le htk1_Ioo.2.le
  have hint_gw : IntervalIntegrable (fun t ↦ |g t * jacobiWeight α β t|) volume tk tk1 :=
    hg_l1.intervalIntegrable_abs.mono_set hsub_uIcc
  have hint_dgw : IntervalIntegrable
      (fun t ↦ |deriv g t * (jacobiPhi t * jacobiWeight α β t)|)
      volume tk tk1 :=
    hg'_l1.intervalIntegrable_abs.mono_set hsub_uIcc
  have hstep : ∀ z : ℝ, 0 ≤ jacobiWeight α β z →
      (∀ t ∈ Icc tk tk1, jacobiWeight α β z ≤ C_f * jacobiWeight α β t) →
      (tk1 - tk) * |g z| ≤ (∫ t in tk..tk1, |g t|) + (tk1 - tk) * ∫ t in tk..tk1, |deriv g t| →
      lobattoDelta α β n ⟨k, by omega⟩ * jacobiWeight α β z * |g z| ≤ rhs := by
    intro z hz_nn hzw h_end
    have h1 : jacobiWeight α β z * ∫ t in tk..tk1, |g t| ≤
        C_f * ∫ t in tk..tk1, |g t * jacobiWeight α β t| := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hlt.le (hint_g.const_mul _)
        (hint_gw.const_mul _) fun t ht ↦ ?_
      have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := ⟨htk_Ioo.1.le.trans ht.1, ht.2.trans htk1_Ioo.2.le⟩
      have hw_nn : 0 ≤ jacobiWeight α β t := jacobiWeight_nonneg α β ht_Icc
      rw [abs_mul, abs_of_nonneg hw_nn]
      calc jacobiWeight α β z * |g t| = |g t| * jacobiWeight α β z := by ring
        _ ≤ |g t| * (C_f * jacobiWeight α β t) :=
            mul_le_mul_of_nonneg_left (hzw t ht) (abs_nonneg _)
        _ = C_f * (|g t| * jacobiWeight α β t) := by ring
    have h2 : jacobiWeight α β z * (tk1 - tk) * ∫ t in tk..tk1, |deriv g t| ≤
        C_f ^ 2 * ((1 / (n : ℝ)) *
          ∫ t in tk..tk1, |deriv g t * (jacobiPhi t * jacobiWeight α β t)|) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hlt.le (hint_dg.const_mul _)
        ((hint_dgw.const_mul _).const_mul _) fun t ht ↦ ?_
      have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := ⟨htk_Ioo.1.le.trans ht.1, ht.2.trans htk1_Ioo.2.le⟩
      have hw_nn : 0 ≤ jacobiWeight α β t := jacobiWeight_nonneg α β ht_Icc
      have hpw_nn : 0 ≤ jacobiPhi t * jacobiWeight α β t := mul_nonneg (jacobiPhi_nonneg t) hw_nn
      have hdt := (hfac n hn k hk1 hkn t ht).2.2
      rw [hdel_eq] at hdt
      rw [abs_mul, abs_of_nonneg hpw_nn]
      have hprod : jacobiWeight α β z * (tk1 - tk) ≤
          (C_f * jacobiWeight α β t) * (C_f * jacobiPhi t / (n : ℝ)) :=
        mul_le_mul (hzw t ht) hdt (sub_nonneg.mpr hlt.le) (mul_nonneg hCf_pos.le hw_nn)
      calc jacobiWeight α β z * (tk1 - tk) * |deriv g t|
          = |deriv g t| * (jacobiWeight α β z * (tk1 - tk)) := by ring
        _ ≤ |deriv g t| * ((C_f * jacobiWeight α β t) * (C_f * jacobiPhi t / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = C_f ^ 2 * (1 / (n : ℝ) * (|deriv g t| * (jacobiPhi t * jacobiWeight α β t))) := by
            ring
    calc lobattoDelta α β n ⟨k, by omega⟩ * jacobiWeight α β z * |g z|
        = jacobiWeight α β z * ((tk1 - tk) * |g z|) := by rw [hdel_eq]; ring
      _ ≤ jacobiWeight α β z *
            ((∫ t in tk..tk1, |g t|) + (tk1 - tk) * ∫ t in tk..tk1, |deriv g t|) :=
          mul_le_mul_of_nonneg_left h_end hz_nn
      _ = jacobiWeight α β z * (∫ t in tk..tk1, |g t|) +
            jacobiWeight α β z * (tk1 - tk) * ∫ t in tk..tk1, |deriv g t| := by ring
      _ ≤ C_f * (∫ t in tk..tk1, |g t * jacobiWeight α β t|) +
            C_f ^ 2 * ((1 / (n : ℝ)) *
              ∫ t in tk..tk1, |deriv g t * (jacobiPhi t * jacobiWeight α β t)|) :=
          add_le_add h1 h2
      _ ≤ max C_f (C_f ^ 2) * (∫ t in tk..tk1, |g t * jacobiWeight α β t|) +
            max C_f (C_f ^ 2) * ((1 / (n : ℝ)) *
              ∫ t in tk..tk1, |deriv g t * (jacobiPhi t * jacobiWeight α β t)|) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ abs_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity)
              (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ abs_nonneg _)))
      _ = rhs := by dsimp [rhs]; ring
  exact ⟨hstep tk (jacobiWeight_nonneg α β (Ioo_subset_Icc_self htk_Ioo))
      (fun t ht ↦ (hfac n hn k hk1 hkn t ht).1) hend_a,
    hstep tk1 (jacobiWeight_nonneg α β (Ioo_subset_Icc_self htk1_Ioo))
      (fun t ht ↦ (hfac n hn k hk1 hkn t ht).2.1) hend_b⟩

/-- Uniform interior Gauss–Jacobi–Lobatto nodal sum bound: for `-1 < α` and `-1 < β`, there
exists `C > 0` independent of `n ≥ 1` and `g` such that
`∑_{k=1}^n w_k |g(t_k)| ≤ C * (‖g‖_{L¹(w)} + (1 / n) * ‖g'‖_{L¹(φ w)})`. -/
theorem lobatto_interior_nodal_sum_bound {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ {g : ℝ → ℝ},
      MemWeightedL1 (jacobiWeight α β) g →
      ACOnOpenUnitInterval g →
      MemWeightedL1 (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) →
      ∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
          |g (gaussJacobiLobattoNode α β n k.castSucc.succ)| ≤
        C * (weightedL1Norm (jacobiWeight α β) g +
          (1 / (n : ℝ)) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by
  let t1_one : ℝ := gaussJacobiLobattoNode α β 1 ⟨1, by omega⟩
  have ht1_mem : t1_one ∈ Ioo (-1 : ℝ) 1 := by
    have h1 : (⟨1, by omega⟩ : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
    change gaussJacobiLobattoNode α β 1 ⟨1, by omega⟩ ∈ Ioo (-1 : ℝ) 1
    rw [h1]; exact gaussJacobiLobattoNode_interior_mem_Ioo hα hβ 1 0
  let a₀ : ℝ := (-1 + t1_one) / 2
  have ha₀_gt : -1 < a₀ := by dsimp [a₀]; linarith [ht1_mem.1]
  have ha₀_lt : a₀ < t1_one := by dsimp [a₀]; linarith [ht1_mem.1]
  have hsub_a₀ : Icc a₀ t1_one ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨ha₀_gt.trans_le ht.1, ht.2.trans_lt ht1_mem.2⟩
  have hne_a₀ : (Icc a₀ t1_one).Nonempty := ⟨a₀, left_mem_Icc.mpr ha₀_lt.le⟩
  have hw_cont : ContinuousOn (jacobiWeight α β) (Icc a₀ t1_one) :=
    (continuousOn_jacobiWeight α β).mono hsub_a₀
  have hpw_cont : ContinuousOn (fun t ↦ jacobiPhi t * jacobiWeight α β t) (Icc a₀ t1_one) :=
    continuous_jacobiPhi.continuousOn.mul hw_cont
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn hne_a₀ hw_cont
  obtain ⟨u₁, hu₁_mem, hu₁_min⟩ := isCompact_Icc.exists_isMinOn hne_a₀ hpw_cont
  let m₀ : ℝ := jacobiWeight α β u₀
  let m₁ : ℝ := jacobiPhi u₁ * jacobiWeight α β u₁
  have hm₀_pos : 0 < m₀ := jacobiWeight_pos α β (hsub_a₀ hu₀_mem)
  have hm₁_pos : 0 < m₁ := mul_pos (jacobiPhi_pos (hsub_a₀ hu₁_mem))
    (jacobiWeight_pos α β (hsub_a₀ hu₁_mem))
  let w1_one : ℝ := gaussJacobiLobattoWeight α β 1 (0 : Fin 1).castSucc.succ
  have hw1_pos : 0 < w1_one := gaussJacobiLobattoWeight_pos hα hβ 1 _
  let C₁ : ℝ := (w1_one / (t1_one - a₀)) * max m₀⁻¹ ((t1_one - a₀) * m₁⁻¹)
  have hC₁_pos : 0 < C₁ := mul_pos (div_pos hw1_pos (sub_pos.mpr ha₀_lt))
    (lt_max_of_lt_left (inv_pos.mpr hm₀_pos))
  obtain ⟨_, _, C_w, hCw_pos, hnw⟩ := lobatto_node_weight_relations hα hβ
  obtain ⟨_, _, C_f, hCf_pos, hfac⟩ := lobatto_interior_factor_equiv hα hβ
  let C₂ : ℝ := 2 * C_w * max C_f (C_f ^ 2)
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun n hn {g} hg_l1 hg_ac hg'_l1 ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h_sum : ∑ k : Fin 1, gaussJacobiLobattoWeight α β 1 k.castSucc.succ *
        |g (gaussJacobiLobattoNode α β 1 k.castSucc.succ)| = w1_one * |g t1_one| := by
      rw [Fin.sum_univ_one]; rfl
    have hg_ac_a₀ : AbsolutelyContinuousOnInterval g a₀ t1_one :=
      hg_ac a₀ t1_one ha₀_gt ha₀_lt.le ht1_mem.2
    obtain ⟨_, hend⟩ := lobatto_interval_endpoint_abs_le ha₀_lt.le hg_ac_a₀
    have hsub_u : uIcc a₀ t1_one ⊆ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le ha₀_lt.le, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc ha₀_gt.le ht1_mem.2.le
    have hI_bd : ∀ (h w : ℝ → ℝ) (m : ℝ), 0 < m → MemWeightedL1 w h →
        IntervalIntegrable (fun t ↦ |h t|) volume a₀ t1_one →
        (∀ t ∈ Icc a₀ t1_one, 0 < w t ∧ m ≤ w t) →
        ∫ t in a₀..t1_one, |h t| ≤ m⁻¹ * weightedL1Norm w h := by
      intro h w m hmpos hw_l1 hint_h hmin
      have hint_hw : IntervalIntegrable (fun t ↦ |h t * w t|) volume a₀ t1_one :=
        hw_l1.intervalIntegrable_abs.mono_set hsub_u
      have h1 : ∫ t in a₀..t1_one, |h t| ≤ ∫ t in a₀..t1_one, m⁻¹ * |h t * w t| := by
        refine intervalIntegral.integral_mono_on ha₀_lt.le hint_h (hint_hw.const_mul _)
          fun t ht ↦ ?_
        obtain ⟨hw_pos, hm_le⟩ := hmin t ht
        rw [abs_mul, abs_of_pos hw_pos]
        calc |h t| = |h t| * 1 := (mul_one _).symm
          _ ≤ |h t| * (m⁻¹ * w t) :=
              mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hmpos).mpr (by linarith)) (abs_nonneg _)
          _ = m⁻¹ * (|h t| * w t) := by ring
      have h2 : ∫ t in a₀..t1_one, |h t * w t| ≤ weightedL1Norm w h := by
        rw [weightedL1Norm_def]
        exact intervalIntegral.integral_mono_interval ha₀_gt.le ha₀_lt.le ht1_mem.2.le
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hw_l1.intervalIntegrable_abs
      rw [intervalIntegral.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hmpos.le))
    have hI_g := hI_bd g (jacobiWeight α β) m₀ hm₀_pos hg_l1
      hg_ac_a₀.continuousOn.abs.intervalIntegrable
      fun t ht ↦ ⟨jacobiWeight_pos α β (hsub_a₀ ht), hu₀_min ht⟩
    have hI_dg := hI_bd (deriv g) (fun t ↦ jacobiPhi t * jacobiWeight α β t) m₁ hm₁_pos hg'_l1
      hg_ac_a₀.intervalIntegrable_deriv.abs
      fun t ht ↦ ⟨mul_pos (jacobiPhi_pos (hsub_a₀ ht)) (jacobiWeight_pos α β (hsub_a₀ ht)),
        hu₁_min ht⟩
    have hgap_pos : 0 < t1_one - a₀ := sub_pos.mpr ha₀_lt
    have hnorm1_nn : 0 ≤ weightedL1Norm (jacobiWeight α β) g := weightedL1Norm_nonneg _ _
    have hnorm2_nn : 0 ≤ weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) :=
      weightedL1Norm_nonneg _ _
    have h_abs_le : |g t1_one| ≤ (t1_one - a₀)⁻¹ *
        ((∫ t in a₀..t1_one, |g t|) + (t1_one - a₀) * ∫ t in a₀..t1_one, |deriv g t|) :=
      (le_inv_mul_iff₀ hgap_pos).mpr hend
    have h_1 : w1_one * |g t1_one| ≤ C₁ * (weightedL1Norm (jacobiWeight α β) g +
        (1 / ((1 : ℕ) : ℝ)) *
          weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by
      calc w1_one * |g t1_one|
          ≤ w1_one * ((t1_one - a₀)⁻¹ *
              ((∫ t in a₀..t1_one, |g t|) + (t1_one - a₀) * ∫ t in a₀..t1_one, |deriv g t|)) :=
            mul_le_mul_of_nonneg_left h_abs_le hw1_pos.le
        _ = (w1_one / (t1_one - a₀)) *
              ((∫ t in a₀..t1_one, |g t|) + (t1_one - a₀) * ∫ t in a₀..t1_one, |deriv g t|) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (w1_one / (t1_one - a₀)) *
              (m₀⁻¹ * weightedL1Norm (jacobiWeight α β) g +
                ((t1_one - a₀) * m₁⁻¹) *
                  weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hI_g ((mul_le_mul_of_nonneg_left hI_dg hgap_pos.le).trans_eq (by ring)))
              (div_nonneg hw1_pos.le hgap_pos.le)
        _ ≤ (w1_one / (t1_one - a₀)) *
              (max m₀⁻¹ ((t1_one - a₀) * m₁⁻¹) * weightedL1Norm (jacobiWeight α β) g +
                max m₀⁻¹ ((t1_one - a₀) * m₁⁻¹) *
                  weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hnorm1_nn)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hnorm2_nn))
              (div_nonneg hw1_pos.le hgap_pos.le)
        _ = C₁ * (weightedL1Norm (jacobiWeight α β) g +
              (1 / ((1 : ℕ) : ℝ)) *
                weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by
            dsimp [C₁]; simp; ring
    rw [h_sum]
    exact h_1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg hnorm1_nn (by positivity)))
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨_, h_int, h_n, _⟩ := hnw n hn1
    have hfac' : ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, 1 ≤ k → ∀ hk : k < m,
        ∀ t ∈ Icc (gaussJacobiLobattoNode α β m ⟨k, by omega⟩)
            (gaussJacobiLobattoNode α β m ⟨k + 1, by omega⟩),
          jacobiWeight α β (gaussJacobiLobattoNode α β m ⟨k, by omega⟩) ≤
              C_f * jacobiWeight α β t ∧
            jacobiWeight α β (gaussJacobiLobattoNode α β m ⟨k + 1, by omega⟩) ≤
              C_f * jacobiWeight α β t ∧
            lobattoDelta α β m ⟨k, by omega⟩ ≤ C_f * jacobiPhi t / (m : ℝ) :=
      fun m hm k hk1 hkm t ht ↦
        ⟨(hfac m hm k hk1 hkm t ht).2.2.1.2, (hfac m hm k hk1 hkm t ht).2.2.2.1.2,
          (hfac m hm k hk1 hkm t ht).2.2.2.2.2⟩
    let φ1 : ℝ → ℝ := fun t ↦ |g t * jacobiWeight α β t|
    let φ2 : ℝ → ℝ := fun t ↦ |deriv g t * (jacobiPhi t * jacobiWeight α β t)|
    have h_split : ∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
          |g (gaussJacobiLobattoNode α β n k.castSucc.succ)| =
        (∑ j : Fin (n - 1), gaussJacobiLobattoWeight α β n ⟨j.val + 1, by omega⟩ *
            |g (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)|) +
          gaussJacobiLobattoWeight α β n ⟨n, by omega⟩ *
            |g (gaussJacobiLobattoNode α β n ⟨n, by omega⟩)| := by
      let term : ℕ → ℝ := fun i ↦ if hi : i < n then
        gaussJacobiLobattoWeight α β n ⟨i + 1, by omega⟩ *
          |g (gaussJacobiLobattoNode α β n ⟨i + 1, by omega⟩)| else 0
      have h_eq : ∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
            |g (gaussJacobiLobattoNode α β n k.castSucc.succ)| =
          ∑ i ∈ Finset.range n, term i := by
        rw [← Fin.sum_univ_eq_sum_range term]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [term]; split_ifs with h <;> [rfl; exact absurd k.isLt h]
      have h_rng : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
      rw [h_eq, h_rng, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range term]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [term]; split_ifs with h <;> [rfl; exact absurd (by omega : j.val < n) h]
      · dsimp [term]; split_ifs with h
        · simp only [Nat.sub_add_cancel hn1]
        · exact absurd (by omega : n - 1 < n) h
    have h_wrap : ∀ {w_val del_w val rhs : ℝ},
        w_val ≤ C_w * del_w → 0 ≤ val → del_w * val ≤ rhs → w_val * val ≤ C_w * rhs := by
      intro w_val del_w val rhs hw hval hbd
      calc w_val * val ≤ (C_w * del_w) * val := mul_le_mul_of_nonneg_right hw hval
        _ = C_w * (del_w * val) := by ring
        _ ≤ C_w * rhs := mul_le_mul_of_nonneg_left hbd hCw_pos.le
    have h_term : ∀ j : Fin (n - 1),
        gaussJacobiLobattoWeight α β n ⟨j.val + 1, by omega⟩ *
            |g (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)| ≤
          (C_w * max C_f (C_f ^ 2)) *
            ((∫ t in (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)..
                (gaussJacobiLobattoNode α β n ⟨j.val + 2, by omega⟩), φ1 t) +
              (1 / (n : ℝ)) * ∫ t in (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)..
                (gaussJacobiLobattoNode α β n ⟨j.val + 2, by omega⟩), φ2 t) := fun j ↦ by
      have hw_le := (h_int (j.val + 1) (by omega) (by omega)).2
      have hbd := (interior_subinterval_weighted_bound hα hβ hCf_pos hfac' hn2
        (k := j.val + 1) (by omega) (by omega) hg_l1 hg_ac hg'_l1).1
      rw [mul_assoc]
      exact (h_wrap hw_le (abs_nonneg _) (by simpa only [mul_assoc] using hbd)).trans_eq (by ring)
    have h_sum_int : ∀ (F : ℝ → ℝ), (∀ t, 0 ≤ F t) → IntervalIntegrable F volume (-1) 1 →
        ∑ j : Fin (n - 1), ∫ t in (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)..
            (gaussJacobiLobattoNode α β n ⟨j.val + 2, by omega⟩), F t ≤
          ∫ t in (-1 : ℝ)..1, F t := fun F hF_nn hF_int ↦ by
      let pts : ℕ → ℝ := fun m ↦ if hm : m + 1 < n + 2 then
        gaussJacobiLobattoNode α β n ⟨m + 1, hm⟩ else 1
      have hpts_eq : ∀ m ≤ n, ∀ hm : m + 1 < n + 2,
          pts m = gaussJacobiLobattoNode α β n ⟨m + 1, hm⟩ := fun m _ hm ↦ by
        dsimp [pts]; split_ifs; rfl
      have hpts_Icc : ∀ m ≤ n - 1, pts m ∈ Icc (-1 : ℝ) 1 := fun m hm ↦ by
        have hm1 : m + 1 < n + 2 := by omega
        rw [hpts_eq m (by omega) hm1]
        exact gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨m + 1, hm1⟩
      have hpts_int : ∀ m < n - 1, IntervalIntegrable F volume (pts m) (pts (m + 1)) := by
        intro m hm
        have ha := hpts_Icc m (by omega)
        have hb := hpts_Icc (m + 1) (by omega)
        exact hF_int.mono_set (by
          rw [uIcc_of_le (by
            rw [hpts_eq m (by omega) (by omega), hpts_eq (m + 1) (by omega) (by omega)]
            exact (strictMono_gaussJacobiLobattoNode hα hβ n (by change m + 1 < m + 2; omega)).le),
            uIcc_of_le (by norm_num)]
          exact Icc_subset_Icc ha.1 hb.2)
      have h_eq_pts : ∑ j : Fin (n - 1), ∫ t in
            (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)..
            (gaussJacobiLobattoNode α β n ⟨j.val + 2, by omega⟩), F t =
          ∑ m ∈ Finset.range (n - 1), ∫ t in pts m..pts (m + 1), F t := by
        rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ∫ t in pts m..pts (m + 1), F t)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpts_eq j.val (by omega) (by omega), hpts_eq (j.val + 1) (by omega) (by omega)]
      rw [h_eq_pts, intervalIntegral.sum_integral_adjacent_intervals hpts_int]
      have h0 := hpts_Icc 0 (Nat.zero_le _)
      have hn_mem := hpts_Icc (n - 1) le_rfl
      have h0_le : pts 0 ≤ pts (n - 1) := by
        rw [hpts_eq 0 (Nat.zero_le _) (by omega), hpts_eq (n - 1) (Nat.sub_le _ _) (by omega)]
        exact (strictMono_gaussJacobiLobattoNode hα hβ n).monotone
          (by change 0 + 1 ≤ n - 1 + 1; omega)
      exact intervalIntegral.integral_mono_interval h0.1 h0_le hn_mem.2
        (Eventually.of_forall hF_nn) hF_int
    have h_first_part : ∑ j : Fin (n - 1), gaussJacobiLobattoWeight α β n ⟨j.val + 1, by omega⟩ *
          |g (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)| ≤
        (C_w * max C_f (C_f ^ 2)) *
          (weightedL1Norm (jacobiWeight α β) g +
            (1 / (n : ℝ)) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by
      have hsum1 : (∑ j : Fin (n - 1), gaussJacobiLobattoWeight α β n ⟨j.val + 1, by omega⟩ *
            |g (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)|) ≤
          ∑ j : Fin (n - 1), (C_w * max C_f (C_f ^ 2)) *
            ((∫ t in (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)..
                (gaussJacobiLobattoNode α β n ⟨j.val + 2, by omega⟩), φ1 t) +
              (1 / (n : ℝ)) * ∫ t in (gaussJacobiLobattoNode α β n ⟨j.val + 1, by omega⟩)..
                (gaussJacobiLobattoNode α β n ⟨j.val + 2, by omega⟩), φ2 t) :=
        Finset.sum_le_sum fun j _ ↦ h_term j
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
      have h_le1 := h_sum_int φ1 (fun _ ↦ abs_nonneg _) hg_l1.intervalIntegrable_abs
      have h_le2 := h_sum_int φ2 (fun _ ↦ abs_nonneg _) hg'_l1.intervalIntegrable_abs
      rw [← weightedL1Norm_def] at h_le1 h_le2
      exact hsum1.trans (mul_le_mul_of_nonneg_left (add_le_add h_le1
        (mul_le_mul_of_nonneg_left h_le2 (by positivity))) (by positivity))
    have h_last_part : gaussJacobiLobattoWeight α β n ⟨n, by omega⟩ *
          |g (gaussJacobiLobattoNode α β n ⟨n, by omega⟩)| ≤
        (C_w * max C_f (C_f ^ 2)) *
          (weightedL1Norm (jacobiWeight α β) g +
            (1 / (n : ℝ)) *
              weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by
      have h_eq_node : (⟨n - 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ := by
        ext; dsimp; omega
      have hbd := (interior_subinterval_weighted_bound hα hβ hCf_pos hfac' hn2
        (k := n - 1) (by omega) (by omega) hg_l1 hg_ac hg'_l1).2
      rw [h_eq_node] at hbd
      have h_single_int : ∀ (F : ℝ → ℝ), (∀ t, 0 ≤ F t) → IntervalIntegrable F volume (-1) 1 →
          ∫ t in (gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩)..
            (gaussJacobiLobattoNode α β n ⟨n, by omega⟩), F t ≤ ∫ t in (-1 : ℝ)..1, F t := by
        intro F hF_nn hF_int
        have ha := gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨n - 1, by omega⟩
        have hb := gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨n, by omega⟩
        have hab : gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩ ≤
            gaussJacobiLobattoNode α β n ⟨n, by omega⟩ :=
          (strictMono_gaussJacobiLobattoNode hα hβ n (by change n - 1 < n; omega)).le
        exact intervalIntegral.integral_mono_interval ha.1 hab hb.2
          (Eventually.of_forall hF_nn) hF_int
      have hI1_le : ∫ t in (gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩)..
          (gaussJacobiLobattoNode α β n ⟨n, by omega⟩), φ1 t ≤
          weightedL1Norm (jacobiWeight α β) g := by
        rw [weightedL1Norm_def]
        exact h_single_int φ1 (fun _ ↦ abs_nonneg _) hg_l1.intervalIntegrable_abs
      have hI2_le : ∫ t in (gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩)..
          (gaussJacobiLobattoNode α β n ⟨n, by omega⟩), φ2 t ≤
          weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) := by
        rw [weightedL1Norm_def]
        exact h_single_int φ2 (fun _ ↦ abs_nonneg _) hg'_l1.intervalIntegrable_abs
      have h1 : gaussJacobiLobattoWeight α β n ⟨n, by omega⟩ *
            |g (gaussJacobiLobattoNode α β n ⟨n, by omega⟩)| ≤
          (C_w * max C_f (C_f ^ 2)) *
            ((∫ t in (gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩)..
                (gaussJacobiLobattoNode α β n ⟨n, by omega⟩), φ1 t) +
              (1 / (n : ℝ)) * ∫ t in (gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩)..
                (gaussJacobiLobattoNode α β n ⟨n, by omega⟩), φ2 t) := by
        rw [mul_assoc]
        exact (h_wrap h_n.2 (abs_nonneg _) (by simpa only [mul_assoc] using hbd)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (add_le_add hI1_le (mul_le_mul_of_nonneg_left hI2_le (by positivity))) (by positivity))
    have h_total : ∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
          |g (gaussJacobiLobattoNode α β n k.castSucc.succ)| ≤
        C₂ * (weightedL1Norm (jacobiWeight α β) g +
          (1 / (n : ℝ)) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by
      rw [h_split]
      have hsum_bd := add_le_add h_first_part h_last_part
      linarith [show C₂ = 2 * C_w * max C_f (C_f ^ 2) by rfl]
    have hnorm1_nn : 0 ≤ weightedL1Norm (jacobiWeight α β) g := weightedL1Norm_nonneg _ _
    have hnorm2_nn : 0 ≤ weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) :=
      weightedL1Norm_nonneg _ _
    exact h_total.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg hnorm1_nn (by positivity)))

/-- Every function in `W_r^1(w^{α,β})` (`-1 < α`, `-1 < β`, `r ≥ 1`) lies in `W_1^1(w^{α,β})`. -/
theorem memWeightedSobolev_one_of_memWeightedSobolev {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {r : ℕ} {g : ℝ → ℝ} (hg : MemWeightedSobolev (jacobiWeight α β) 1 r g) :
    MemWeightedSobolev (jacobiWeight α β) 1 1 g := by
  rw [memWeightedSobolev_one_iff]
  refine ⟨hg.memWeightedLp, ?_, ?_⟩
  · rcases eq_or_lt_of_le hg.one_le with hr1 | hr2
    · rw [← hr1] at hg; simpa using hg.acOnOpenUnitInterval
    · have hle : (1 : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (by omega : 1 ≤ r - 1)
      exact ContDiffOn.acOnOpenUnitInterval (hg.contDiffOn.of_le hle)
  · simpa [iteratedDeriv_one] using
      (hg.memWeightedL1_iteratedDeriv_of_le hα hβ le_rfl hg.one_le).memWeightedLp_one

private lemma exists_pos_first_node_right_margin {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₀ > 0, ∀ n : ℕ, 1 ≤ n →
      gaussJacobiLobattoNode α β n ⟨1, by omega⟩ ≤ 1 - c₀ := by
  obtain ⟨_, _, C₁, _, hbd⟩ := exists_pos_gaussJacobiLobattoNode_one_add_bounds hα hβ
  let N₀ : ℕ := Nat.ceil C₁ + 1
  let s : ℕ → ℝ := fun m ↦
    if hm : 1 ≤ m then 1 - gaussJacobiLobattoNode α β m ⟨1, by omega⟩ else 1
  have hs_pos : ∀ m : ℕ, 0 < s m := fun m ↦ by
    dsimp [s]
    split_ifs with hm
    · change 0 < 1 - gaussJacobiLobattoNode α β m (⟨0, hm⟩ : Fin m).castSucc.succ
      exact sub_pos.mpr (gaussJacobiLobattoNode_interior_mem_Ioo hα hβ m ⟨0, hm⟩).2
    · exact zero_lt_one
  let S : Finset ℕ := insert 0 (Finset.range N₀)
  have hSne : S.Nonempty := Finset.insert_nonempty 0 _
  let c₀ : ℝ := min 1 (S.inf' hSne s)
  have hc₀ : 0 < c₀ := lt_min zero_lt_one ((Finset.lt_inf'_iff hSne).mpr fun m _ ↦ hs_pos m)
  refine ⟨c₀, hc₀, fun n hn ↦ ?_⟩
  by_cases hnN : n < N₀
  · have hmem : n ∈ S := Finset.mem_insert_of_mem (Finset.mem_range.mpr hnN)
    have hle : c₀ ≤ s n := (min_le_right 1 _).trans (Finset.inf'_le s hmem)
    have h1_eq : (1 : Fin (n + 2)) = ⟨1, by omega⟩ := by
      ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
    dsimp [s] at hle
    split_ifs at hle
    rw [h1_eq] at hle
    linarith
  · push Not at hnN
    have hC_le : C₁ ≤ (n : ℝ) ^ 2 := by
      have h1 : C₁ ≤ (N₀ : ℝ) := by dsimp [N₀]; push_cast; linarith [Nat.le_ceil C₁]
      have h2 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have h3 : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hnN
      nlinarith
    have hdiv : C₁ / (n : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hC_le
    have h1add := (hbd n hn).2
    have hc_le : c₀ ≤ 1 := min_le_left _ _
    linarith

private lemma exists_pos_lobatto_interior_margin {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₀ > 0, ∀ n : ℕ, 1 ≤ n →
      gaussJacobiLobattoNode α β n ⟨1, by omega⟩ ≤ 1 - c₀ ∧
        -1 + c₀ ≤ gaussJacobiLobattoNode α β n ⟨n, by omega⟩ := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_pos_first_node_right_margin hα hβ
  obtain ⟨c₂, hc₂, h2⟩ := exists_pos_first_node_right_margin hβ hα
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun n hn ↦ ⟨?_, ?_⟩⟩
  · linarith [h1 n hn, min_le_left c₁ c₂]
  · have hrev : (⟨n, by omega⟩ : Fin (n + 2)).rev = ⟨1, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    have heq := gaussJacobiLobattoNode_eq_neg_rev hα hβ n ⟨n, by omega⟩
    rw [hrev] at heq
    linarith [h2 n hn, min_le_right c₁ c₂]

private lemma div_sq_rpow_eq_aux {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (c / (n : ℝ) ^ 2) ^ s = c ^ s / (n : ℝ) ^ (2 * s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.div_rpow hc.le (sq_nonneg (n : ℝ)), ← Real.rpow_natCast (n : ℝ) 2,
    ← Real.rpow_mul hn_pos.le]
  push_cast
  rfl

private lemma weight_le_ratio_rpow_aux {w C_w c gap : ℝ} {n : ℕ} {s : ℝ} (hc : 0 < c)
    (hCw : 0 ≤ C_w) (hs : 0 ≤ s) (hn : 1 ≤ n)
    (hw : w ≤ C_w / (n : ℝ) ^ (2 * s)) (hgap : c / (n : ℝ) ^ 2 ≤ gap) :
    w ≤ (C_w / c ^ s) * gap ^ s := by
  have hcp : 0 < c ^ s := Real.rpow_pos_of_pos hc s
  have hpow : c ^ s / (n : ℝ) ^ (2 * s) ≤ gap ^ s := by
    rw [← div_sq_rpow_eq_aux hc hn s]
    exact Real.rpow_le_rpow (by positivity) hgap hs
  calc w ≤ C_w / (n : ℝ) ^ (2 * s) := hw
    _ = (C_w / c ^ s) * (c ^ s / (n : ℝ) ^ (2 * s)) := by field_simp [hcp.ne']
    _ ≤ (C_w / c ^ s) * gap ^ s := mul_le_mul_of_nonneg_left hpow (div_nonneg hCw hcp.le)

/-- Repaired Gauss–Jacobi–Lobatto weighted nodal sum inequality under the sharp endpoint trace
conditions `2 * α + 2 ≤ r` and `2 * β + 2 ≤ r`, and `ContinuousOn` on `[-1, 1]`. -/
theorem lobatto_nodal_sum_bound_repaired {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {r : ℕ}
    (hr : 1 ≤ r) (hrα : 2 * α + 2 ≤ (r : ℝ)) (hrβ : 2 * β + 2 ≤ (r : ℝ)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {g : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 r g →
      ContinuousOn g (Icc (-1 : ℝ) 1) →
      ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j *
          |g (gaussJacobiLobattoNode α β n j)| ≤
        C * (weightedL1Norm (jacobiWeight α β) g +
          (1 / (n : ℝ)) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) +
          (1 / (n : ℝ) ^ r) *
            weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
              (iteratedDeriv r g)) := by
  obtain ⟨c₀, hc₀, hmarg⟩ := exists_pos_lobatto_interior_margin hα hβ
  obtain ⟨C_i, hCi, h_int⟩ := lobatto_interior_nodal_sum_bound hα hβ
  obtain ⟨_, _, C_w0, hCw0, hw0⟩ := lobatto_weight_zero_asymptotics hα hβ
  obtain ⟨_, _, C_wn, hCwn, hwn⟩ :=
    exists_pos_gaussJacobiLobattoWeight_last_bounds_of_pos hα hβ
  obtain ⟨c₁, hc₁, C₁, hC₁, ht1_bd⟩ := exists_pos_gaussJacobiLobattoNode_one_add_bounds hα hβ
  obtain ⟨c₂, hc₂, C₂, hC₂, htn_bd⟩ := exists_pos_gaussJacobiLobattoNode_one_sub_bounds hα hβ
  obtain ⟨C_L, hCL, h_left⟩ :=
    exists_pos_endpoint_left_weightedL1Norm_bound_of_memWeightedSobolev
      (α := α) (β := β) hr hrβ hc₀
  obtain ⟨C_R, hCR, h_right⟩ :=
    exists_pos_endpoint_right_weightedL1Norm_bound_of_memWeightedSobolev
      (α := α) (β := β) hr hrα hc₀
  let K_L : ℝ := C_w0 / c₁ ^ (β + 1)
  let K_R : ℝ := C_wn / c₂ ^ (α + 1)
  let A_L : ℝ := K_L * C_L * max 1 (C₁ ^ ((r : ℝ) / 2))
  let A_R : ℝ := K_R * C_R * max 1 (C₂ ^ ((r : ℝ) / 2))
  let C : ℝ := A_L + C_i + A_R
  have hKL : 0 < K_L := div_pos hCw0 (Real.rpow_pos_of_pos hc₁ _)
  have hKR : 0 < K_R := div_pos hCwn (Real.rpow_pos_of_pos hc₂ _)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {n} hn {g} hg_sob hg_cont ↦ ?_⟩
  have hg_1 := memWeightedSobolev_one_of_memWeightedSobolev hα hβ hg_sob
  obtain ⟨hg_lp, hg_ac, hg'_lp⟩ := (memWeightedSobolev_one_iff _ _ _).mp hg_1
  have hg_l1 := (memWeightedL1_iff_memWeightedLp_one _ _).mpr hg_lp
  have hg'_l1 := (memWeightedL1_iff_memWeightedLp_one _ _).mpr hg'_lp
  have h_mid := h_int n hn hg_l1 hg_ac hg'_l1
  let t1 : ℝ := gaussJacobiLobattoNode α β n ⟨1, by omega⟩
  let tn : ℝ := gaussJacobiLobattoNode α β n ⟨n, by omega⟩
  have ht1_eq : (⟨1, by omega⟩ : Fin (n + 2)) = (⟨0, hn⟩ : Fin n).castSucc.succ := by
    ext; simp
  have htn_eq : (⟨n, by omega⟩ : Fin (n + 2)) = (⟨n - 1, by omega⟩ : Fin n).castSucc.succ := by
    ext; simp; omega
  have ht1_Ioo : t1 ∈ Ioo (-1 : ℝ) 1 := by
    change gaussJacobiLobattoNode α β n ⟨1, by omega⟩ ∈ Ioo (-1 : ℝ) 1
    rw [ht1_eq]; exact gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n ⟨0, hn⟩
  have htn_Ioo : tn ∈ Ioo (-1 : ℝ) 1 := by
    change gaussJacobiLobattoNode α β n ⟨n, by omega⟩ ∈ Ioo (-1 : ℝ) 1
    rw [htn_eq]; exact gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n ⟨n - 1, by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_r2_nn : 0 ≤ (r : ℝ) / 2 := by positivity
  have hL_trace := h_left ht1_Ioo.1 (hmarg n hn).1 hg_sob
    (hg_cont.mono (Icc_subset_Icc le_rfl ht1_Ioo.2.le))
  have hR_trace := h_right (hmarg n hn).2 htn_Ioo.2 hg_sob
    (hg_cont.mono (Icc_subset_Icc htn_Ioo.1.le le_rfl))
  have h_nr_eq : (n : ℝ) ^ (2 * ((r : ℝ) / 2)) = (n : ℝ) ^ r := by
    rw [show 2 * ((r : ℝ) / 2) = (r : ℝ) by ring, Real.rpow_natCast]
  have hw0_le : gaussJacobiLobattoWeight α β n 0 ≤ K_L * (1 + t1) ^ (β + 1) := by
    have hw0_hi := (hw0 n hn).2
    rw [show (2 * β + 2 : ℝ) = 2 * (β + 1) by ring] at hw0_hi
    exact weight_le_ratio_rpow_aux hc₁ hCw0.le (by linarith) hn hw0_hi (ht1_bd n hn).1
  have ht1_r2 : (1 + t1) ^ ((r : ℝ) / 2) ≤ C₁ ^ ((r : ℝ) / 2) / (n : ℝ) ^ r := by
    rw [← h_nr_eq, ← div_sq_rpow_eq_aux hC₁ hn]
    exact Real.rpow_le_rpow (by linarith [ht1_Ioo.1]) (ht1_bd n hn).2 h_r2_nn
  have hwn_le : gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ≤ K_R * (1 - tn) ^ (α + 1) := by
    have hwn_hi := (hwn n hn).2
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
      show (2 * α + 2 : ℝ) = 2 * (α + 1) by ring] at hwn_hi
    exact weight_le_ratio_rpow_aux hc₂ hCwn.le (by linarith) hn hwn_hi (htn_bd n hn).1
  have htn_r2 : (1 - tn) ^ ((r : ℝ) / 2) ≤ C₂ ^ ((r : ℝ) / 2) / (n : ℝ) ^ r := by
    rw [← h_nr_eq, ← div_sq_rpow_eq_aux hC₂ hn]
    exact Real.rpow_le_rpow (sub_nonneg.mpr htn_Ioo.2.le) (htn_bd n hn).2 h_r2_nn
  set N0 := weightedL1Norm (jacobiWeight α β) g
  set N1 := weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)
  set Nr := weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) (iteratedDeriv r g)
  have hN0_nn : 0 ≤ N0 := weightedL1Norm_nonneg _ _
  have hN1_nn : 0 ≤ N1 := weightedL1Norm_nonneg _ _
  have hNr_nn : 0 ≤ Nr := weightedL1Norm_nonneg _ _
  set T := N0 + (1 / (n : ℝ)) * N1 + (1 / (n : ℝ) ^ r) * Nr
  have hend_bd : ∀ {w gval K C_e gap_p gap_r C_g : ℝ},
      0 < K → 0 < C_e → 0 ≤ gval → w ≤ K * gap_p →
      gap_p * gval ≤ C_e * (N0 + gap_r * Nr) → gap_r ≤ C_g / (n : ℝ) ^ r →
      w * gval ≤ K * C_e * max 1 C_g * T := by
    intro w gval K C_e gap_p gap_r C_g hK hCe hgval hw htr hgr
    calc w * gval ≤ (K * gap_p) * gval := mul_le_mul_of_nonneg_right hw hgval
      _ = K * (gap_p * gval) := by ring
      _ ≤ K * (C_e * (N0 + gap_r * Nr)) := mul_le_mul_of_nonneg_left htr hK.le
      _ ≤ K * (C_e * (N0 + (C_g / (n : ℝ) ^ r) * Nr)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hgr hNr_nn)) hCe.le) hK.le
      _ = K * C_e * (1 * N0 + C_g * ((1 / (n : ℝ) ^ r) * Nr)) := by ring
      _ ≤ K * C_e * (max 1 C_g * N0 + max 1 C_g * ((1 / (n : ℝ) ^ r) * Nr)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (by positivity) hNr_nn))) (mul_nonneg hK.le hCe.le)
      _ = K * C_e * max 1 C_g * (N0 + (1 / (n : ℝ) ^ r) * Nr) := by ring
      _ ≤ K * C_e * max 1 C_g * T := by
          dsimp [T]
          exact mul_le_mul_of_nonneg_left
            (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / n) hN1_nn])
            (mul_nonneg (mul_nonneg hK.le hCe.le) (le_trans zero_le_one (le_max_left _ _)))
  have h0_bound : gaussJacobiLobattoWeight α β n 0 * |g (-1)| ≤ A_L * T :=
    hend_bd hKL hCL (abs_nonneg _) hw0_le hL_trace ht1_r2
  have hlast_bound : gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) * |g 1| ≤ A_R * T :=
    hend_bd hKR hCR (abs_nonneg _) hwn_le hR_trace htn_r2
  have hmid_bound : ∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
        |g (gaussJacobiLobattoNode α β n k.castSucc.succ)| ≤ C_i * T := by
    refine h_mid.trans (mul_le_mul_of_nonneg_left ?_ hCi.le)
    dsimp [T]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ r) hNr_nn]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, gaussJacobiLobattoNode_zero, gaussJacobiLobattoNode_last,
    ← add_assoc]
  calc gaussJacobiLobattoWeight α β n 0 * |g (-1)| +
        (∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
          |g (gaussJacobiLobattoNode α β n k.castSucc.succ)|) +
        gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) * |g 1|
      ≤ A_L * T + C_i * T + A_R * T := add_le_add (add_le_add h0_bound hmid_bound) hlast_bound
    _ = C * T := by dsimp [C]; ring

/-- Order `r = 1` specialization of the repaired Gauss–Jacobi–Lobatto weighted nodal sum
inequality for `2 * α + 2 ≤ 1`, `2 * β + 2 ≤ 1`, and `ContinuousOn` on `[-1, 1]`. -/
theorem lobatto_nodal_sum_bound_r1 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hα_le : 2 * α + 2 ≤ 1) (hβ_le : 2 * β + 2 ≤ 1) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {g : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 1 g →
      ContinuousOn g (Icc (-1 : ℝ) 1) →
      ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j *
          |g (gaussJacobiLobattoNode α β n j)| ≤
        C * (weightedL1Norm (jacobiWeight α β) g +
          (1 / (n : ℝ)) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := lobatto_nodal_sum_bound_repaired hα hβ le_rfl
    (by simpa using hα_le) (by simpa using hβ_le)
  refine ⟨2 * C₀, by positivity, fun {n} hn {g} hg hg_cont ↦ ?_⟩
  have h := hbd hn hg hg_cont
  simp only [pow_one, iteratedDeriv_one] at h
  have hnorm_nn : 0 ≤ weightedL1Norm (jacobiWeight α β) g := weightedL1Norm_nonneg _ _
  refine h.trans ?_
  calc C₀ * (weightedL1Norm (jacobiWeight α β) g +
          (1 / (n : ℝ)) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) +
          (1 / (n : ℝ)) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g))
      ≤ C₀ * (2 * weightedL1Norm (jacobiWeight α β) g +
          2 * ((1 / (n : ℝ)) *
            weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    _ = (2 * C₀) * (weightedL1Norm (jacobiWeight α β) g +
          (1 / (n : ℝ)) *
            weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g)) := by ring

/-- Mastroianni–Russo first-order weighted `L^1` derivative-error inequality for polynomials of
degree at most `2 * n + 1`. -/
theorem mastroianni_russo_derivative_bound {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ (n : ℕ) {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 1 f →
      ∀ P : ℝ[X], P.natDegree ≤ 2 * n + 1 →
        weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
            (fun t ↦ deriv f t - P.derivative.eval t) ≤
          C₀ * (2 * (n : ℝ) + 2) * weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
            C₁ * bestWeightedPolyError
              (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1 (2 * n) (deriv f) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ := weightedL1Norm_deriv_sub_poly_le hα hβ
  refine ⟨C₀, C₁, hC₀, hC₁, fun n {f} hf P hP ↦ ?_⟩
  have h := hbd (m := 2 * n + 1) (by omega) hf P hP
  have h_deg : 2 * n + 1 - 1 = 2 * n := by omega
  have h_cast : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 := by push_cast; ring
  rwa [h_deg, h_cast] at h

/-- Mastroianni–Russo order-`r` weighted `L^1` derivative-error inequality (`1 ≤ r ≤ 2 * n + 1`)
for polynomials of degree at most `2 * n + 1`. -/
theorem mastroianni_russo_iteratedDeriv_bound {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {n : ℕ}, r ≤ 2 * n + 1 → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 r f →
      ∀ P : ℝ[X], P.natDegree ≤ 2 * n + 1 →
        weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
            (fun t ↦ iteratedDeriv r f t - (Polynomial.derivative^[r] P).eval t) ≤
          C₀ * (2 * (n : ℝ) + 2) ^ r *
              weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
            C₁ * bestWeightedPolyError
              (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1 (2 * n + 1 - r)
                (iteratedDeriv r f) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ := weightedL1Norm_iteratedDeriv_sub_poly_le hα hβ hr
  refine ⟨C₀, C₁, hC₀, hC₁, fun {n} hrn {f} hf P hP ↦ ?_⟩
  have h := hbd (m := 2 * n + 1) hrn hf P hP
  have h_cast : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 := by push_cast; ring
  rwa [h_cast] at h

/-! ### Section 3: Repaired Theorem 3.2 Quadrature Error Estimates -/

private lemma polynomial_contDiff (P : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun t ↦ P.eval t) := by
  have hfun : (fun t ↦ P.eval t) = fun t ↦ ∑ i ∈ P.support, P.coeff i * t ^ i := by
    ext t; simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma iteratedDeriv_poly_eval (P : ℝ[X]) :
    ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ P.eval t) = fun t ↦ (Polynomial.derivative^[k] P).eval t
  | 0 => rfl
  | k + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_poly_eval P k, Function.iterate_succ_apply']
      ext t
      exact ((Polynomial.derivative^[k] P).hasDerivAt t).deriv

private lemma weightedL1Norm_iteratedDeriv_sub_poly {α β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {f : ℝ → ℝ} (hf : MemWeightedSobolev (jacobiWeight α β) 1 r f) (P : ℝ[X]) (w : ℝ → ℝ) :
    weightedL1Norm w (iteratedDeriv r (fun t ↦ f t - P.eval t)) =
      weightedL1Norm w (fun t ↦ iteratedDeriv r f t - (Polynomial.derivative^[r] P).eval t) := by
  refine weightedL1Norm_congr_ae ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hmem := ae_restrict_mem (μ := volume) (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo
  filter_upwards [hf.acOnOpenUnitInterval.ae_differentiableAt, hmem] with t ht_diff ht
  have hev : iteratedDeriv (r - 1) (fun x ↦ f x - P.eval x) =ᶠ[𝓝 t]
      fun x ↦ iteratedDeriv (r - 1) f x - iteratedDeriv (r - 1) (fun y ↦ P.eval y) x := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦ ?_
    exact iteratedDeriv_fun_sub (hf.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hx))
      ((polynomial_contDiff P (r - 1 : ℕ)).contDiffAt)
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  have hP_diff : DifferentiableAt ℝ (iteratedDeriv (r - 1) (fun y ↦ P.eval y)) t := by
    rw [iteratedDeriv_poly_eval]
    exact ((Polynomial.derivative^[r - 1] P).hasDerivAt t).differentiableAt
  rw [hr_eq, iteratedDeriv_succ, hev.deriv_eq, deriv_fun_sub ht_diff hP_diff,
    ← iteratedDeriv_succ, ← hr_eq, ← iteratedDeriv_succ, ← hr_eq, iteratedDeriv_poly_eval]

private lemma inv_n_mul_bestError_deriv_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → r ≤ 2 * n + 1 → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 r f →
      (1 / (n : ℝ)) * bestWeightedPolyError
          (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1 (2 * n) (deriv f) ≤
        C / (2 * (n : ℝ)) ^ r * bestWeightedPolyError
          (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1 (2 * n + 1 - r) (iteratedDeriv r f) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨2, by norm_num, fun {n} hn _ {f} _ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [pow_one, iteratedDeriv_one, Nat.add_sub_cancel]
    have h_eq : (1 / (n : ℝ)) = 2 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
    rw [h_eq]
  · set r' : ℕ := r - 1
    have hr' : 1 ≤ r' := by omega
    have hr_succ : r = r' + 1 := by omega
    obtain ⟨C_f, hCf, hfav⟩ :=
      jacobi_favard_iterated (α := α + 1 / 2) (β := β + 1 / 2) (p := 1) le_rfl
        (by linarith) (by linarith) hr'
    refine ⟨2 * C_f, by positivity, fun {n} hn hrn {f} hf_sob ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hf_d : MemWeightedSobolev (jacobiWeight (α + 1 / 2) (β + 1 / 2)) 1 r' (deriv f) :=
      MemWeightedSobolev.deriv_jacobiWeight hα hβ hr' (hr_succ ▸ hf_sob)
    have hbd := hfav (n := 2 * n) (by omega) hf_d
    have hw1 : (fun t ↦ jacobiPhi t * jacobiWeight α β t) =ᵐ[
        volume.restrict (Ioc (-1 : ℝ) 1)] jacobiWeight (α + 1 / 2) (β + 1 / 2) := by
      simpa only [pow_one, Nat.cast_one] using ae_jacobiPhi_pow_mul_jacobiWeight_Ioc α β 1
    have hw2 : (fun t ↦ jacobiPhi t ^ r' * jacobiWeight (α + 1 / 2) (β + 1 / 2) t) =ᵐ[
        volume.restrict (Ioc (-1 : ℝ) 1)] fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, EventuallyEq,
        ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [jacobiPhi_pow_mul_jacobiWeight (α + 1 / 2) (β + 1 / 2) r' ht,
        jacobiPhi_pow_mul_jacobiWeight α β r ht, hr_succ]
      push_cast
      ring_nf
    rw [← bestWeightedPolyError_congr_weight_ae hw1, bestWeightedPolyError_congr_weight_ae hw2,
      ← iteratedDeriv_succ', ← hr_succ, show 2 * n - r' = 2 * n + 1 - r by omega] at hbd
    push_cast at hbd
    calc (1 / (n : ℝ)) * bestWeightedPolyError
            (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1 (2 * n) (deriv f)
        ≤ (1 / (n : ℝ)) * (C_f / (2 * (n : ℝ)) ^ r' * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1 (2 * n + 1 - r)
              (iteratedDeriv r f)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 2 * C_f / (2 * (n : ℝ)) ^ r * bestWeightedPolyError
            (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1 (2 * n + 1 - r)
              (iteratedDeriv r f) := by
          rw [hr_succ, pow_succ]
          field_simp [hn_pos.ne']

/-- Repaired Gauss–Jacobi–Lobatto weighted `L^1` Sobolev quadrature error estimate: for `-1 < α`,
`-1 < β`, `r ≥ 1`, `2 * α + 2 ≤ r`, and `2 * β + 2 ≤ r`, there exists `C > 0` independent of `n`
and `f` such that `|e_n(f)| ≤ C / (2 * n)^r * E_{2n + 1 - r}(f^{(r)})_{φ^r w^{α,β}, 1}` whenever
`1 ≤ n`, `r ≤ 2 * n + 1`, `f ∈ W_r^1(w^{α,β})`, and `ContinuousOn f (Icc (-1) 1)`. -/
theorem quadr_error_estimate {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {r : ℕ}
    (hr : 1 ≤ r) (hrα : 2 * α + 2 ≤ (r : ℝ)) (hrβ : 2 * β + 2 ≤ (r : ℝ)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → r ≤ 2 * n + 1 → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 r f → ContinuousOn f (Icc (-1 : ℝ) 1) →
      |gaussJacobiLobattoError α β n f| ≤
        C / (2 * (n : ℝ)) ^ r *
          bestWeightedPolyError (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1
            (2 * n + 1 - r) (iteratedDeriv r f) := by
  obtain ⟨C_s, hCs, h_sum⟩ := lobatto_nodal_sum_bound_repaired hα hβ hr hrα hrβ
  obtain ⟨C₀_d, C₁_d, hC0d, hC1d, h_mr1⟩ := mastroianni_russo_derivative_bound hα hβ
  obtain ⟨C₀_r, C₁_r, hC0r, hC1r, h_mrr⟩ := mastroianni_russo_iteratedDeriv_bound hα hβ hr
  obtain ⟨C_fav, hCfav, h_fav⟩ :=
    jacobi_favard_iterated (α := α) (β := β) (p := 1) le_rfl (by linarith) (by linarith) hr
  obtain ⟨C_d', hCd', h_deriv⟩ := inv_n_mul_bestError_deriv_le hα hβ hr
  let A : ℝ := 1 + C_s * (1 + 4 * C₀_d + 4 ^ r * C₀_r)
  have hA : 0 < A := by positivity
  let C : ℝ := A * C_fav + C_s * C₁_d * C_d' + C_s * C₁_r * 2 ^ r
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {n} hn hrn {f} hf_sob hf_cont ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_1 := memWeightedSobolev_one_of_memWeightedSobolev hα hβ hf_sob
  let E_d : ℝ := bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1
    (2 * n) (deriv f)
  let E_r : ℝ := bestWeightedPolyError (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1
    (2 * n + 1 - r) (iteratedDeriv r f)
  have hEd_nn : 0 ≤ E_d := bestWeightedPolyError_nonneg _ _ _ _
  have hEr_nn : 0 ≤ E_r := bestWeightedPolyError_nonneg _ _ _ _
  have h_poly_step : ∀ P : ℝ[X], P.natDegree ≤ 2 * n + 1 →
      |gaussJacobiLobattoError α β n f| ≤
        A * weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
          ((C_s * C₁_d) * ((1 / (n : ℝ)) * E_d) +
            (C_s * C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r) := fun P hP ↦ by
    let g : ℝ → ℝ := fun t ↦ f t - P.eval t
    have hg_sob : MemWeightedSobolev (jacobiWeight α β) 1 r g :=
      hf_sob.sub (MemWeightedSobolev.poly hα hβ hr P)
    have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := hf_cont.sub P.continuous.continuousOn
    have herr_eq : gaussJacobiLobattoError α β n f = gaussJacobiLobattoError α β n g := by
      have hsub := gaussJacobiLobattoError_sub hα hβ n hf_cont P.continuous.continuousOn
      have hex := lobatto_exactness hα hβ n hP
      change gaussJacobiLobattoError α β n g = _ at hsub
      linarith
    have herr_abs : |gaussJacobiLobattoError α β n g| ≤
        weightedL1Norm (jacobiWeight α β) g +
          ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j *
            |g (gaussJacobiLobattoNode α β n j)| := by
      rw [gaussJacobiLobattoError_def]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [weightedL1Norm_def]
        refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans_eq ?_
        exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_pos (gaussJacobiLobattoWeight_pos hα hβ n j)]
    have hs_bd := h_sum hn hg_sob hg_cont
    have hd_norm : weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) =
        weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
          (fun t ↦ deriv f t - P.derivative.eval t) := by
      simpa only [pow_one, iteratedDeriv_one, Function.iterate_one] using
        weightedL1Norm_iteratedDeriv_sub_poly le_rfl hf_1 P
          (fun t ↦ jacobiPhi t * jacobiWeight α β t)
    have hr_norm : weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
          (iteratedDeriv r g) =
        weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
          (fun t ↦ iteratedDeriv r f t - (Polynomial.derivative^[r] P).eval t) :=
      weightedL1Norm_iteratedDeriv_sub_poly hr hf_sob P
        (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
    have hmr_d := h_mr1 n hf_1 P hP
    have hmr_r := h_mrr hrn hf_sob P hP
    have h_ratio : (2 * (n : ℝ) + 2) / (n : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hn_pos]
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h_ratio_r : (2 * (n : ℝ) + 2) ^ r / (n : ℝ) ^ r ≤ 4 ^ r := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) h_ratio r
    have h_ng_nn : 0 ≤ weightedL1Norm (jacobiWeight α β) g := weightedL1Norm_nonneg _ _
    have h_inv_d : (1 / (n : ℝ)) *
          weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) ≤
        4 * C₀_d * weightedL1Norm (jacobiWeight α β) g + C₁_d * ((1 / (n : ℝ)) * E_d) := by
      rw [hd_norm]
      calc (1 / (n : ℝ)) * weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t)
              (fun t ↦ deriv f t - P.derivative.eval t)
          ≤ (1 / (n : ℝ)) * (C₀_d * (2 * (n : ℝ) + 2) * weightedL1Norm (jacobiWeight α β) g +
              C₁_d * E_d) := mul_le_mul_of_nonneg_left hmr_d (by positivity)
        _ = C₀_d * ((2 * (n : ℝ) + 2) / (n : ℝ)) * weightedL1Norm (jacobiWeight α β) g +
              C₁_d * ((1 / (n : ℝ)) * E_d) := by ring
        _ ≤ C₀_d * 4 * weightedL1Norm (jacobiWeight α β) g + C₁_d * ((1 / (n : ℝ)) * E_d) := by
            gcongr
        _ = 4 * C₀_d * weightedL1Norm (jacobiWeight α β) g + C₁_d * ((1 / (n : ℝ)) * E_d) := by
            ring
    have h_inv_r : (1 / (n : ℝ) ^ r) *
          weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) (iteratedDeriv r g) ≤
        4 ^ r * C₀_r * weightedL1Norm (jacobiWeight α β) g +
          (C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r := by
      rw [hr_norm]
      have h_pow_eq : (1 / (n : ℝ) ^ r) = 2 ^ r / (2 * (n : ℝ)) ^ r := by
        rw [mul_pow]; field_simp [hn_pos.ne']
      calc (1 / (n : ℝ) ^ r) * weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
              (fun t ↦ iteratedDeriv r f t - (Polynomial.derivative^[r] P).eval t)
          ≤ (1 / (n : ℝ) ^ r) * (C₀_r * (2 * (n : ℝ) + 2) ^ r *
              weightedL1Norm (jacobiWeight α β) g + C₁_r * E_r) :=
            mul_le_mul_of_nonneg_left hmr_r (by positivity)
        _ = C₀_r * ((2 * (n : ℝ) + 2) ^ r / (n : ℝ) ^ r) *
              weightedL1Norm (jacobiWeight α β) g +
              C₁_r * (1 / (n : ℝ) ^ r) * E_r := by ring
        _ ≤ C₀_r * 4 ^ r * weightedL1Norm (jacobiWeight α β) g +
              C₁_r * (2 ^ r / (2 * (n : ℝ)) ^ r) * E_r := by
            rw [← h_pow_eq]; gcongr
        _ = 4 ^ r * C₀_r * weightedL1Norm (jacobiWeight α β) g +
              (C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r := by ring
    calc |gaussJacobiLobattoError α β n f|
        = |gaussJacobiLobattoError α β n g| := by rw [herr_eq]
      _ ≤ weightedL1Norm (jacobiWeight α β) g +
            ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j *
              |g (gaussJacobiLobattoNode α β n j)| := herr_abs
      _ ≤ weightedL1Norm (jacobiWeight α β) g +
            C_s * (weightedL1Norm (jacobiWeight α β) g +
              (1 / (n : ℝ)) *
                weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (deriv g) +
              (1 / (n : ℝ) ^ r) *
                weightedL1Norm (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t)
                  (iteratedDeriv r g)) := add_le_add le_rfl hs_bd
      _ ≤ weightedL1Norm (jacobiWeight α β) g +
            C_s * (weightedL1Norm (jacobiWeight α β) g +
              (4 * C₀_d * weightedL1Norm (jacobiWeight α β) g + C₁_d * ((1 / (n : ℝ)) * E_d)) +
              (4 ^ r * C₀_r * weightedL1Norm (jacobiWeight α β) g +
                (C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r)) := by gcongr
      _ = A * weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) +
            ((C_s * C₁_d) * ((1 / (n : ℝ)) * E_d) +
              (C_s * C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r) := by dsimp [A, g]; ring
  have h_inf : |gaussJacobiLobattoError α β n f| ≤
      A * bestWeightedPolyError (jacobiWeight α β) 1 (2 * n + 1) f +
        ((C_s * C₁_d) * ((1 / (n : ℝ)) * E_d) +
          (C_s * C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r) := by
    rw [← sub_le_iff_le_add, ← inv_mul_le_iff₀ hA]
    refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
    rw [weightedLpNorm_one, inv_mul_le_iff₀ hA, sub_le_iff_le_add]
    exact h_poly_step P hP
  have h_fav_f : bestWeightedPolyError (jacobiWeight α β) 1 (2 * n + 1) f ≤
      C_fav / (2 * (n : ℝ)) ^ r * E_r := by
    have h1 := h_fav (n := 2 * n + 1) hrn hf_sob
    have h_le : 2 * (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h_pow : (2 * (n : ℝ)) ^ r ≤ ((2 * n + 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (by positivity) h_le r
    have h_div : C_fav / ((2 * n + 1 : ℕ) : ℝ) ^ r ≤ C_fav / (2 * (n : ℝ)) ^ r :=
      div_le_div_of_nonneg_left hCfav.le (by positivity) h_pow
    exact h1.trans (mul_le_mul_of_nonneg_right h_div hEr_nn)
  have h_fav_d : (1 / (n : ℝ)) * E_d ≤ C_d' / (2 * (n : ℝ)) ^ r * E_r :=
    h_deriv hn hrn hf_sob
  calc |gaussJacobiLobattoError α β n f|
      ≤ A * bestWeightedPolyError (jacobiWeight α β) 1 (2 * n + 1) f +
          ((C_s * C₁_d) * ((1 / (n : ℝ)) * E_d) +
            (C_s * C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r) := h_inf
    _ ≤ A * (C_fav / (2 * (n : ℝ)) ^ r * E_r) +
          ((C_s * C₁_d) * (C_d' / (2 * (n : ℝ)) ^ r * E_r) +
            (C_s * C₁_r * 2 ^ r) / (2 * (n : ℝ)) ^ r * E_r) := by gcongr
    _ = C / (2 * (n : ℝ)) ^ r * E_r := by dsimp [C]; ring

/-- Order `r = 1` specialization of the repaired Gauss–Jacobi–Lobatto weighted `L^1` Sobolev
quadrature error estimate for `2 * α + 2 ≤ 1`, `2 * β + 2 ≤ 1`, and `n ≥ 1`. -/
theorem quadr_error_estimate_r1 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hα_le : 2 * α + 2 ≤ 1) (hβ_le : 2 * β + 2 ≤ 1) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {f : ℝ → ℝ},
      MemWeightedSobolev (jacobiWeight α β) 1 1 f → ContinuousOn f (Icc (-1 : ℝ) 1) →
      |gaussJacobiLobattoError α β n f| ≤
        C / (2 * (n : ℝ)) *
          bestWeightedPolyError (fun t ↦ jacobiPhi t * jacobiWeight α β t) 1 (2 * n)
            (deriv f) := by
  obtain ⟨C, hC, hbd⟩ := quadr_error_estimate hα hβ le_rfl
    (by simpa using hα_le) (by simpa using hβ_le)
  refine ⟨C, hC, fun {n} hn {f} hf hf_cont ↦ ?_⟩
  have h := hbd hn (by omega) hf hf_cont
  simpa only [pow_one, Nat.add_sub_cancel, iteratedDeriv_one] using h

private lemma eqOn_iteratedDeriv_Ioo_aux {f g : ℝ → ℝ} (hfg : EqOn f g (Ioo (-1 : ℝ) 1)) :
    ∀ k : ℕ, EqOn (iteratedDeriv k f) (iteratedDeriv k g) (Ioo (-1 : ℝ) 1)
  | 0 => fun _ ht ↦ by simpa using hfg ht
  | k + 1 => fun t ht ↦ by
      have ih := eqOn_iteratedDeriv_Ioo_aux hfg k
      have hev : iteratedDeriv k f =ᶠ[𝓝 t] iteratedDeriv k g :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ih hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]

/-- Canonical continuous trace version of the repaired Gauss–Jacobi–Lobatto quadrature error
estimate: assuming only `f ∈ W_r^1(w^{α,β})` (`1 ≤ r`, `2 * α + 2 ≤ r`, `2 * β + 2 ≤ r`), `f`
admits a unique continuous modification `f_ext` on `[-1, 1]` agreeing with `f` outside `[-1, 1]`
and on `(-1, 1)`, and `f_ext` satisfies the same `O((2n)^{-r} E_{2n+1-r}(f^{(r)}))` error bound. -/
theorem quadr_error_estimate_canonical_trace {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {r : ℕ}
    (hr : 1 ≤ r) (hrα : 2 * α + 2 ≤ (r : ℝ)) (hrβ : 2 * β + 2 ≤ (r : ℝ)) :
    ∃ C > 0, ∀ {f : ℝ → ℝ}, MemWeightedSobolev (jacobiWeight α β) 1 r f →
      ∃! f_ext : ℝ → ℝ,
        (∀ t ∉ Icc (-1 : ℝ) 1, f_ext t = f t) ∧
        EqOn f_ext f (Ioo (-1 : ℝ) 1) ∧
        ContinuousOn f_ext (Icc (-1 : ℝ) 1) ∧
        ∀ {n : ℕ}, 1 ≤ n → r ≤ 2 * n + 1 →
          |gaussJacobiLobattoError α β n f_ext| ≤
            C / (2 * (n : ℝ)) ^ r *
              bestWeightedPolyError (fun t ↦ jacobiPhi t ^ r * jacobiWeight α β t) 1
                (2 * n + 1 - r) (iteratedDeriv r f) := by
  obtain ⟨C, hC, hbd⟩ := quadr_error_estimate hα hβ hr hrα hrβ
  refine ⟨C, hC, fun {f} hf_sob ↦ ?_⟩
  obtain ⟨f_ext, ⟨hout, hIoo, hcont⟩, huniq⟩ :=
    exists_unique_continuousOn_Icc_eqOn_Ioo_of_memWeightedSobolev hr hrα hrβ hf_sob
  have h_ext_sob : MemWeightedSobolev (jacobiWeight α β) 1 r f_ext := hf_sob.congr_Ioo hIoo
  have h_ae : iteratedDeriv r f_ext =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] iteratedDeriv r f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, EventuallyEq,
      ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ eqOn_iteratedDeriv_Ioo_aux hIoo r ht
  refine ⟨f_ext, ⟨hout, hIoo, hcont, fun {n} hn hrn ↦ ?_⟩, ?_⟩
  · have h1 := hbd hn hrn h_ext_sob hcont
    rwa [bestWeightedPolyError_congr_ae h_ae] at h1
  · rintro h ⟨hh_out, hh_Ioo, hh_cont, _⟩
    exact huniq h ⟨hh_out, hh_Ioo, hh_cont⟩

/-! ### Non-degenerate Intended-Domain Witness -/

/-- Concrete non-degenerate intended-domain witness at `α = 0, β = 0, r = 2, n = 1` for
`f(t) = (1 - t)^{3/2}`: `f ∈ W_2^1(w^{0,0})`, `f` is continuous on `[-1, 1]` but not `C^2`, the
trace and degree conditions hold, and `|e_1(f)| = (20 - 14 * √2) / 15 > 0`. -/
theorem quadr_error_estimate_rpow_witness :
    let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (3 / 2 : ℝ)
    MemWeightedSobolev (jacobiWeight 0 0) 1 2 f ∧
      ContinuousOn f (Icc (-1 : ℝ) 1) ∧
      ¬ ContDiffOn ℝ 2 f (Icc (-1 : ℝ) 1) ∧
      2 * (0 : ℝ) + 2 ≤ (2 : ℕ) ∧
      1 ≤ 1 ∧
      2 ≤ 2 * 1 + 1 ∧
      |gaussJacobiLobattoError 0 0 1 f| = (20 - 14 * Real.sqrt 2) / 15 ∧
      0 < |gaussJacobiLobattoError 0 0 1 f| := by
  intro f
  have hf_cont : Continuous f :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hf_smooth_Ioo : ContDiffOn ℝ 2 f (Ioo (-1 : ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hd1_Ioo : ∀ t ∈ Ioo (-1 : ℝ) 1, deriv f t = -(3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
    have hrp := hsub.rpow_const (p := (3 / 2 : ℝ)) (Or.inl h1t.ne')
    change HasDerivAt f _ t at hrp
    rw [hrp.deriv, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring]
    ring
  have hd2_Ioo : ∀ t ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv 2 f t = (3 / 4 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hev : deriv f =ᶠ[𝓝 t] fun s : ℝ ↦ -(3 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hd1_Ioo s hs
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
    have hrp := (hsub.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1t.ne')).const_mul (-(3 / 2 : ℝ))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hrp.deriv,
      show (1 / 2 : ℝ) - 1 = -1 / 2 by ring]
    ring
  have hf_sob : MemWeightedSobolev (jacobiWeight 0 0) 1 2 f := by
    have hLp : MemWeightedLp (jacobiWeight 0 0) 1 f :=
      (memWeightedL1_jacobiWeight_of_continuousOn (by norm_num) (by norm_num)
        hf_cont.continuousOn).memWeightedLp_one
    have hcd1 : ContDiffOn ℝ 1 f (Ioo (-1 : ℝ) 1) := hf_smooth_Ioo.of_le (by norm_num)
    have hAC1 : ACOnOpenUnitInterval (iteratedDeriv 1 f) := by
      rw [iteratedDeriv_one]
      exact ContDiffOn.acOnOpenUnitInterval
        (hf_smooth_Ioo.deriv_of_isOpen isOpen_Ioo (by norm_num))
    have hD2_l1 : MemWeightedL1 (fun t ↦ jacobiPhi t ^ 2 * jacobiWeight 0 0 t)
        (iteratedDeriv 2 f) := by
      rw [memWeightedL1_iff_integrableOn_Ioo]
      let h_prod : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) * (1 + t)
      have hh_cont : ContinuousOn h_prod (Icc (-1 : ℝ) 1) :=
        ((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
          fun _ ↦ Or.inr (by norm_num))).mul (continuous_const.add continuous_id)).continuousOn
      have hh_int : IntegrableOn h_prod (Ioo (-1 : ℝ) 1) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
          (hh_cont.intervalIntegrable_of_Icc (by norm_num))).mono_set Ioo_subset_Ioc_self
      refine hh_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [hd2_Ioo t ht, jacobiPhi_pow_mul_jacobiWeight 0 0 2 ht, jacobiWeight_def,
        show (0 : ℝ) + ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
      dsimp [h_prod]
      have hrp_prod : (1 - t) ^ (-1 / 2 : ℝ) * (1 - t) = (1 - t) ^ (1 / 2 : ℝ) := by
        calc (1 - t) ^ (-1 / 2 : ℝ) * (1 - t)
            = (1 - t) ^ (-1 / 2 : ℝ) * (1 - t) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (1 - t) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add h1t]; norm_num
      symm
      calc (3 / 4 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) * ((1 - t) * (1 + t))
          = (3 / 4 : ℝ) * ((1 - t) ^ (-1 / 2 : ℝ) * (1 - t)) * (1 + t) := by ring
        _ = (3 / 4 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) * (1 + t) := by rw [hrp_prod]
    exact ⟨by norm_num, hLp, hcd1, hAC1, hD2_l1.memWeightedLp_one⟩
  have hnot_c2 : ¬ ContDiffOn ℝ 2 f (Icc (-1 : ℝ) 1) := by
    intro hc2
    have hcont_d2 : ContinuousOn (iteratedDerivWithin 2 f (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
      hc2.continuousOn_iteratedDerivWithin rfl.le (uniqueDiffOn_Icc (by norm_num))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d2
    set B : ℝ := max (M + 1) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set ε : ℝ := (2 * B)⁻¹ ^ 2
    have hε_pos : 0 < ε := by positivity
    have h2B_ge : 2 ≤ 2 * B := by linarith [le_max_right (M + 1) 1]
    have hinv_le : (2 * B)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos h2B_ge
    have hε_le : ε ≤ 1 / 4 := by
      dsimp [ε]; nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * B)]
    set t₀ : ℝ := 1 - ε
    have ht₀_Ioo : t₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have ht₀_Icc : t₀ ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht₀_Ioo
    have hid_eq : iteratedDerivWithin 2 f (Icc (-1 : ℝ) 1) t₀ = iteratedDeriv 2 f t₀ :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        (hc2.contDiffAt (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)) ht₀_Icc
    have hf_d2 : iteratedDeriv 2 f t₀ = (3 / 4 : ℝ) * ε ^ (-1 / 2 : ℝ) := by
      rw [hd2_Ioo t₀ ht₀_Ioo]; dsimp [t₀]; ring_nf
    have hε_rpow : ε ^ (-1 / 2 : ℝ) = 2 * B := by
      dsimp [ε]
      rw [← Real.rpow_natCast ((2 * B)⁻¹) 2, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp [hB_pos.ne']
    have hval : iteratedDerivWithin 2 f (Icc (-1 : ℝ) 1) t₀ = (3 / 2 : ℝ) * B := by
      rw [hid_eq, hf_d2, hε_rpow]; ring
    have hbd := hM t₀ ht₀_Icc
    rw [hval, Real.norm_of_nonneg (by positivity)] at hbd
    have hBM : M + 1 ≤ B := le_max_left _ _
    linarith
  have hsqrt_lt : 14 * Real.sqrt 2 < 20 := by
    have hsq : (14 * Real.sqrt 2) ^ 2 < 20 ^ 2 := by
      calc (14 * Real.sqrt 2) ^ 2 = 196 * (Real.sqrt 2) ^ 2 := by ring
        _ = 196 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ < 20 ^ 2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have herr_val : |gaussJacobiLobattoError 0 0 1 f| = (20 - 14 * Real.sqrt 2) / 15 := by
    rw [gaussJacobiLobattoError_def]
    have hint : ∫ t in (-1 : ℝ)..1, jacobiWeight 0 0 t * f t = 8 * Real.sqrt 2 / 5 := by
      have heq : ∫ t in (-1 : ℝ)..1, jacobiWeight 0 0 t * f t =
          ∫ t in (-1 : ℝ)..1, (1 - t) ^ (3 / 2 : ℝ) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul]
      let F : ℝ → ℝ := fun t ↦ -(2 / 5 : ℝ) * (1 - t) ^ (5 / 2 : ℝ)
      have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((1 - t) ^ (3 / 2 : ℝ)) t := fun t _ ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
        have hrp := (hsub.rpow_const (p := (5 / 2 : ℝ)) (Or.inr (by norm_num))).const_mul
          (-(2 / 5 : ℝ))
        refine hrp.congr_deriv ?_
        rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by ring]
        ring
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hf_cont.intervalIntegrable _ _)]
      dsimp [F]
      have h1 : (1 - (1 : ℝ)) ^ (5 / 2 : ℝ) = 0 := by norm_num
      have h2 : (1 - (-1 : ℝ)) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
        rw [show (1 - (-1 : ℝ)) = 2 by ring, show (5 / 2 : ℝ) = 2 + 1 / 2 by ring,
          Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
        norm_num
      rw [h1, h2]
      ring
    have hsum : ∑ j : Fin 3, gaussJacobiLobattoWeight 0 0 1 j *
          f (gaussJacobiLobattoNode 0 0 1 j) = (2 * Real.sqrt 2 + 4) / 3 := by
      have hn := gaussJacobiLobattoNode_legendre_one
      have hw := gaussJacobiLobattoWeight_legendre_one
      rw [Fin.sum_univ_three]
      change gaussJacobiLobattoWeight 0 0 1 0 * f (gaussJacobiLobattoNode 0 0 1 0) +
        gaussJacobiLobattoWeight 0 0 1 1 * f (gaussJacobiLobattoNode 0 0 1 1) +
        gaussJacobiLobattoWeight 0 0 1 2 * f (gaussJacobiLobattoNode 0 0 1 2) = _
      rw [hn.1, hn.2.1, hn.2.2, hw.1, hw.2.1, hw.2.2]
      dsimp [f]
      have h0 : (1 - (-1 : ℝ)) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        rw [show (1 - (-1 : ℝ)) = 2 by ring, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring,
          Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have h1 : (1 - (0 : ℝ)) ^ (3 / 2 : ℝ) = 1 := by norm_num
      have h2 : (1 - (1 : ℝ)) ^ (3 / 2 : ℝ) = 0 := by norm_num
      rw [h0, h1, h2]
      ring
    rw [hint, hsum, show 8 * Real.sqrt 2 / 5 - (2 * Real.sqrt 2 + 4) / 3 =
        -((20 - 14 * Real.sqrt 2) / 15) by ring, abs_neg, abs_of_pos (by linarith)]
  have herr_pos : 0 < |gaussJacobiLobattoError 0 0 1 f| := by
    rw [herr_val]
    linarith
  exact ⟨hf_sob, hf_cont.continuousOn, hnot_c2, by norm_num, le_rfl, by norm_num, herr_val,
    herr_pos⟩

end Papers.arxiv_2201_08454
end
