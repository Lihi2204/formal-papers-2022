module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05696.SphereQuadrants

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Strict Positive Definiteness and Counterexamples on Sphere Quadrants $\mathbb{S}^d_{k,+}$

Completes Section 3 of Buhmann and Xu, *Positive definite functions on a regular domain*
(`arXiv:2204.05696v3`, `main.tex`, Theorem 3.1 and Theorem 3.2), under standard Lean axioms:

1. **Hemisphere counterexample (`HemisphereCounterexample`)**: constructs an explicit continuous
   profile `hemisphereCounterexampleFn` on `[-1, 1]` that lies in $\Phi(\mathbb{S}^2_{k,+})$ for
   every $1 \le k \le 3$ (`k = 3` is the closed upper hemisphere $\mathbb{S}^2_{3,+}$) while having
   `gegenbauerCoeff (1 / 2) hemisphereCounterexampleFn 0 = -1 / 100 < 0` and hence failing
   membership in $\Phi(\mathbb{S}^2)$.
2. **Quadrant strict positive definiteness (Theorem 3.2)**: proves the open-quadrant
   characterization ($f \in \mathrm{S}\Phi(\mathring{\mathbb{S}}^d_{k,+}) \iff
   \mathcal{F}\text{.Infinite}$ for all $1 \le k \le d + 1$) and the exact closed-quadrant
   trichotomy across $k = 1$, $k = 2$, and $3 \le k \le d + 1$.
3. **Boundary-antipode counterexamples and `k`-separation witnesses**: proves that `Real.cosh` lies
   in $\Phi(\mathbb{S}^d)$ with infinitely many positive Fourier--Gegenbauer coefficients yet fails
   strict positive definiteness on closed $\mathbb{S}^d_{k,+}$ for all $2 \le k \le d + 1$, while
   succeeding on $\mathbb{S}^d_{1,+}$ and $\mathring{\mathbb{S}}^d_{k,+}$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `hemisphereCounterexampleFn`, `hemisphereCounterexampleFn_def`,
  `continuousOn_hemisphereCounterexampleFn`, `gegenbauerCoeff_hemisphereCounterexampleFn_zero`,
  `not_isPosDefOnDomain_sphere_hemisphereCounterexampleFn`,
  `isPosDefOnDomain_upperHemisphere_hemisphereCounterexampleFn`,
  `isPosDefOnDomain_sphereQuadrant_hemisphereCounterexampleFn`,
  `exists_posDefOnDomain_upperHemisphere_not_sphere`.
* `infinite_gegenbauerCoeff_pos_of_isStrictlyPosDefOnDomain_subset`,
  `posDef_cosDistMatrix_sphere_of_antipodeFree`,
  `isStrictlyPosDefOnDomain_openSphereQuadrant_iff`,
  `isStrictlyPosDefOnDistDomain_openSphereQuadrant_iff`,
  `isStrictlyPosDefOnDomain_sphereQuadrant_one_iff`,
  `isStrictlyPosDefOnDistDomain_sphereQuadrant_one_iff`,
  `isStrictlyPosDefOnDomain_sphereQuadrant_two_iff`,
  `isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le`.
* `isStrictlyPosDefOnDomain_exp_sphereQuadrant`,
  `not_isStrictlyPosDefOnDomain_cosh_sphereQuadrant_of_two_le`,
  `isStrictlyPosDefOnDomain_cosh_sphereQuadrant_one`,
  `isStrictlyPosDefOnDomain_cosh_openSphereQuadrant`,
  `add_cosh_sphereQuadrant_witness`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 3, Theorem 3.1 and Theorem 3.2:
  `hemisphereCounterexampleFn`, `exists_posDefOnDomain_upperHemisphere_not_sphere`,
  `isStrictlyPosDefOnDomain_openSphereQuadrant_iff`,
  `isStrictlyPosDefOnDomain_sphereQuadrant_one_iff`,
  `isStrictlyPosDefOnDomain_sphereQuadrant_two_iff`,
  `isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le`,
  `isStrictlyPosDefOnDomain_exp_sphereQuadrant`,
  `not_isStrictlyPosDefOnDomain_cosh_sphereQuadrant_of_two_le` (see `README.md` for formalization
  notes on Theorems 3.1 and 3.2).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

private lemma sphere_inner_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ η : sphere (0 : E) 1) : ⟪(ξ : E), (η : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
  change -1 ≤ ⟪(ξ : E), (η : E)⟫ ∧ ⟪(ξ : E), (η : E)⟫ ≤ 1
  rw [← abs_le]
  calc |⟪(ξ : E), (η : E)⟫| ≤ ‖(ξ : E)‖ * ‖(η : E)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [mem_sphere_zero_iff_norm.mp ξ.2, mem_sphere_zero_iff_norm.mp η.2, mul_one]

/-! ### Section 2b: Counterexample disproving $\Phi(\mathbb{S}^2_{3,+}) = \Phi(\mathbb{S}^2)$ -/

section HemisphereCounterexample

private def ceCoeff : ℕ → ℝ
  | 0 => -1 / 100
  | n + 1 => 1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2

private lemma ceCoeff_eq_ite (n : ℕ) :
    ceCoeff n = if n = 0 then (-1 / 100 : ℝ) else 1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2 := by
  cases n with
  | zero => simp [ceCoeff]
  | succ m => simp [ceCoeff]; ring

private lemma ceCoeff_succ_nonneg (n : ℕ) : 0 ≤ ceCoeff (n + 1) := by
  dsimp only [ceCoeff]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos h1) (by nlinarith))

private lemma ceCoeff_succ_eq (n : ℕ) :
    ceCoeff (n + 1) = (2 * ((n + 1 : ℕ) : ℝ) + 1) /
      (((n + 1 : ℕ) : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
  dsimp only [ceCoeff]
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  push_cast; field_simp [h1, h2]; ring

private lemma summable_ceCoeff_succ : Summable (fun n : ℕ ↦ ceCoeff (n + 1)) := by
  refine summable_of_sum_range_le (c := 1) (fun n ↦ ceCoeff_succ_nonneg n) fun N ↦ ?_
  have htel : ∑ n ∈ Finset.range N, ceCoeff (n + 1) = 1 - 1 / ((N : ℝ) + 1) ^ 2 := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp only [ceCoeff]; push_cast; ring
  rw [htel]; linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) ^ 2 by positivity]

private lemma eval_one_gegenbauerPoly_half (n : ℕ) :
    (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval 1 = 1 := by
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma (by norm_num : (0 : ℝ) < 1 / 2),
    show (n : ℝ) + 2 * (1 / 2 : ℝ) = (n : ℝ) + 1 by ring,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.Gamma_one, mul_one,
    Real.Gamma_nat_eq_factorial, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

private lemma summable_abs_ceCoeff_mul_eval_one :
    Summable (fun n : ℕ ↦ |ceCoeff n| * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval 1) := by
  rw [← summable_nat_add_iff 1]
  refine summable_ceCoeff_succ.congr fun n ↦ ?_
  rw [eval_one_gegenbauerPoly_half, mul_one, abs_of_nonneg (ceCoeff_succ_nonneg n)]

/-- Explicit counterexample profile on `[-1, 1]`,
$$f(t) = -\frac{1}{100} + \sum_{n=1}^{\infty}
  \left(\frac{1}{n^2} - \frac{1}{(n+1)^2}\right) P_n(t),$$
which is continuous on `[-1, 1]` and positive definite on the closed upper hemisphere
`sphereQuadrant 2 3`, yet has `gegenbauerCoeff (1 / 2) f 0 = -1 / 100 < 0` and therefore fails
to belong to `Φ(𝕊^2)`. -/
def hemisphereCounterexampleFn (t : ℝ) : ℝ :=
  ∑' n : ℕ,
    (if n = 0 then (-1 / 100 : ℝ) else 1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2) *
      (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval t

/-- Definitional unfolding of `hemisphereCounterexampleFn`. -/
theorem hemisphereCounterexampleFn_def (t : ℝ) :
    hemisphereCounterexampleFn t =
      ∑' n : ℕ,
        (if n = 0 then (-1 / 100 : ℝ) else 1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2) *
          (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval t := by rfl

private lemma hemisphereCounterexampleFn_eq_ceCoeff (t : ℝ) :
    hemisphereCounterexampleFn t =
      ∑' n : ℕ, ceCoeff n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval t := by
  rw [hemisphereCounterexampleFn_def]
  exact tsum_congr fun n ↦ by rw [ceCoeff_eq_ite]

/-- `hemisphereCounterexampleFn` is continuous on `[-1, 1]`. -/
theorem continuousOn_hemisphereCounterexampleFn :
    ContinuousOn hemisphereCounterexampleFn (Icc (-1 : ℝ) 1) := by
  rw [show hemisphereCounterexampleFn =
      fun t ↦ ∑' n : ℕ, ceCoeff n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval t from
    funext hemisphereCounterexampleFn_eq_ceCoeff]
  exact (Polynomial.tendstoUniformlyOn_gegenbauer_series (by norm_num : (0 : ℝ) < 1 / 2)
    summable_abs_ceCoeff_mul_eval_one).2.1

/-- `hemisphereCounterexampleFn` has negative degree-0 Legendre--Gegenbauer coefficient
`-1 / 100`. -/
theorem gegenbauerCoeff_hemisphereCounterexampleFn_zero :
    Polynomial.gegenbauerCoeff (1 / 2 : ℝ) hemisphereCounterexampleFn 0 = -1 / 100 := by
  rw [show hemisphereCounterexampleFn =
      fun t ↦ ∑' n : ℕ, ceCoeff n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval t from
    funext hemisphereCounterexampleFn_eq_ceCoeff,
    (Polynomial.tendstoUniformlyOn_gegenbauer_series (by norm_num : (0 : ℝ) < 1 / 2)
      summable_abs_ceCoeff_mul_eval_one).2.2 0]
  rfl

/-- `hemisphereCounterexampleFn` is *not* positive definite on the full 2-sphere $\mathbb{S}^2$. -/
theorem not_isPosDefOnDomain_sphere_hemisphereCounterexampleFn :
    ¬ IsPosDefOnDomain
      (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫)
      hemisphereCounterexampleFn := by
  intro hf
  have hnn := (posSemidef_zonal_sphere_iff (d := 2) (by omega)
    continuousOn_hemisphereCounterexampleFn).mp hf.posSemidef 0
  rw [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num,
    gegenbauerCoeff_hemisphereCounterexampleFn_zero] at hnn
  linarith

private def cePsi (t : ℝ) : ℝ := if 0 ≤ t then 1 else 1 - 6 * t ^ 2
private def ceH (t : ℝ) : ℝ := if t < 0 then 12 - 36 * t ^ 2 else 0

private lemma continuous_cePsi : Continuous cePsi := by
  have heq : cePsi = fun t : ℝ ↦ 1 - 6 * (min t 0) ^ 2 := by
    ext t; dsimp only [cePsi]; split_ifs with h
    · rw [min_eq_right h]; ring
    · rw [min_eq_left (le_of_not_ge h)]
  rw [heq]; fun_prop

private lemma integral_neg_one_zero_eq_of_lt {f g : ℝ → ℝ} (hg : Continuous g)
    (hfg : ∀ t < 0, f t = g t) :
    IntervalIntegrable f volume (-1) 0 ∧ ∫ t in (-1 : ℝ)..0, f t = ∫ t in (-1 : ℝ)..0, g t := by
  have hcongr : f =ᵐ[volume.restrict (Ioc (-1 : ℝ) 0)] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne0] with t ht0 htIoc
    exact hfg t (lt_of_le_of_ne htIoc.2 ht0)
  have hle : (-1 : ℝ) ≤ 0 := by norm_num
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (hg.intervalIntegrable (-1) 0)).congr hcongr.symm), ?_⟩
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  exact integral_congr_ae hcongr

private lemma integral_zero_one_eq_of_ge {f g : ℝ → ℝ} (hg : Continuous g)
    (hfg : ∀ t : ℝ, 0 ≤ t → f t = g t) :
    IntervalIntegrable f volume 0 1 ∧ ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, g t := by
  have hcongr : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun t ht ↦ hfg t ht.1.le
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hg.intervalIntegrable 0 1)).congr hcongr.symm), ?_⟩
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht; exact hfg t ht.1

private lemma gegenbauerNormSq_half (n : ℕ) :
    Polynomial.gegenbauerNormSq (1 / 2 : ℝ) n = 2 / (2 * (n : ℝ) + 1) := by
  rw [Polynomial.gegenbauerNormSq_eq (by norm_num : (0 : ℝ) < 1 / 2) n,
    show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one,
    show (n : ℝ) + 2 * (1 / 2 : ℝ) = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
    show (1 / 2 : ℝ) = 1 / 2 by rfl, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [Real.pi_pos.ne', hnf, h2n1]

private lemma gegenbauerCoeff_cePsi_zero :
    Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi 0 = 0 := by
  rw [Polynomial.gegenbauerCoeff_def]
  have hint : ∫ t in (-1 : ℝ)..1,
      cePsi t * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) 0).eval t *
        (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) = 0 := by
    simp_rw [Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, mul_one,
      sub_self, Real.rpow_zero, mul_one]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (continuous_cePsi.intervalIntegrable (-1) 0) (continuous_cePsi.intervalIntegrable 0 1)
    have hl := (integral_neg_one_zero_eq_of_lt (f := cePsi)
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - 6 * t ^ 2)
      fun t ht ↦ by dsimp only [cePsi]; rw [ite_eq_right (not_le.mpr ht)]).2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t - 2 * t ^ 3) (f' := fun t : ℝ ↦ 1 - 6 * t ^ 2) (a := -1) (b := 0)
      (fun t _ ↦ ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul 2)).congr_deriv
        (by norm_num; ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - 6 * t ^ 2).intervalIntegrable (-1) 0)
    have hr := (integral_zero_one_eq_of_ge (f := cePsi) continuous_const
      fun t ht ↦ by dsimp only [cePsi]; rw [ite_eq_left ht]).2
    rw [← hsplit, hl, hftc, hr]; norm_num
  rw [hint, mul_zero]

private lemma gegenbauerCoeff_cePsi_mul_eq (n : ℕ) :
    (n : ℝ) * ((n : ℝ) + 1) * Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi n =
      Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n := by
  let P := Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n
  have hode (t : ℝ) : (1 - t ^ 2) * P.derivative.derivative.eval t - 2 * t * P.derivative.eval t +
      (n : ℝ) * ((n : ℝ) + 1) * P.eval t = 0 := by
    have h := congrArg (Polynomial.eval t) (Polynomial.gegenbauerPoly_ode ℝ (1 / 2 : ℝ) n)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h
    convert h using 1; ring
  let F₁ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * P.derivative.eval t
  let F₂ : ℝ → ℝ := fun t ↦
    (1 - 6 * t ^ 2) * (1 - t ^ 2) * P.derivative.eval t + 12 * t * (1 - t ^ 2) * P.eval t
  have hF₁ (t : ℝ) : HasDerivAt F₁ (-((n : ℝ) * ((n : ℝ) + 1)) * P.eval t) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
    convert h1.mul (P.derivative.hasDerivAt t) using 1; linarith [hode t]
  have hF₂ (t : ℝ) :
      HasDerivAt F₂ (-((n : ℝ) * ((n : ℝ) + 1)) * ((1 - 6 * t ^ 2) * P.eval t) +
        (12 - 36 * t ^ 2) * P.eval t) t := by
    have ha1 : HasDerivAt (fun x : ℝ ↦ 1 - 6 * x ^ 2) (-12 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 6) using 1; ring
    have hb : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
    have hA : HasDerivAt (fun x : ℝ ↦ (1 - 6 * x ^ 2) * (1 - x ^ 2))
        (-12 * t * (1 - t ^ 2) + (1 - 6 * t ^ 2) * (-2 * t)) t := ha1.mul hb
    have hB : HasDerivAt (fun x : ℝ ↦ 12 * x * (1 - x ^ 2)) (12 - 36 * t ^ 2) t := by
      have ha2 : HasDerivAt (fun x : ℝ ↦ 12 * x) 12 t := by
        simpa using (hasDerivAt_id t).const_mul (12 : ℝ)
      convert ha2.mul hb using 1; ring
    convert (hA.mul (P.derivative.hasDerivAt t)).add (hB.mul (P.hasDerivAt t)) using 1
    linear_combination -((1 - 6 * t ^ 2) * hode t)
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ ↦ hF₁ t) ((by fun_prop : Continuous fun t ↦
      -((n : ℝ) * ((n : ℝ) + 1)) * P.eval t).intervalIntegrable _ _)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 0)
    (fun t _ ↦ hF₂ t) ((by fun_prop : Continuous fun t ↦
      -((n : ℝ) * ((n : ℝ) + 1)) * ((1 - 6 * t ^ 2) * P.eval t) +
        (12 - 36 * t ^ 2) * P.eval t).intervalIntegrable _ _)
  have hF₁_diff : F₁ 1 - F₁ 0 = -P.derivative.eval 0 := by simp [F₁]
  have hF₂_diff : F₂ 0 - F₂ (-1) = P.derivative.eval 0 := by simp [F₂]
  have hl_psi := integral_neg_one_zero_eq_of_lt (f := fun t ↦ cePsi t * P.eval t)
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - 6 * t ^ 2) * P.eval t)
    fun t ht ↦ by dsimp only [cePsi]; rw [ite_eq_right (not_le.mpr ht)]
  have hr_psi := integral_zero_one_eq_of_ge (f := fun t ↦ cePsi t * P.eval t) P.continuous
    fun t ht ↦ by dsimp only [cePsi]; rw [ite_eq_left ht, one_mul]
  have hl_H := integral_neg_one_zero_eq_of_lt (f := fun t ↦ ceH t * P.eval t)
    (by fun_prop : Continuous fun t : ℝ ↦ (12 - 36 * t ^ 2) * P.eval t)
    fun t ht ↦ by dsimp only [ceH]; rw [ite_eq_left ht]
  have hr_H := integral_zero_one_eq_of_ge (f := fun t ↦ ceH t * P.eval t) continuous_const
    fun t ht ↦ by dsimp only [ceH]; rw [ite_eq_right (not_lt.mpr ht), zero_mul]
  have hint_cePsi : ∫ t in (-1 : ℝ)..1, cePsi t * P.eval t =
      (∫ t in (-1 : ℝ)..0, (1 - 6 * t ^ 2) * P.eval t) + ∫ t in (0 : ℝ)..1, P.eval t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hl_psi.1 hr_psi.1, hl_psi.2, hr_psi.2]
  have hint_ceH : ∫ t in (-1 : ℝ)..1, ceH t * P.eval t =
      ∫ t in (-1 : ℝ)..0, (12 - 36 * t ^ 2) * P.eval t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hl_H.1 hr_H.1,
      hl_H.2, hr_H.2, intervalIntegral.integral_zero, add_zero]
  rw [hF₁_diff, intervalIntegral.integral_const_mul] at hftc1
  rw [hF₂_diff, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦
        -((n : ℝ) * ((n : ℝ) + 1)) * ((1 - 6 * t ^ 2) * P.eval t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ (12 - 36 * t ^ 2) * P.eval t).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc2
  rw [Polynomial.gegenbauerCoeff_def, Polynomial.gegenbauerCoeff_def]
  simp_rw [sub_self, Real.rpow_zero, mul_one]
  change (n : ℝ) * ((n : ℝ) + 1) *
      ((Polynomial.gegenbauerNormSq (1 / 2) n)⁻¹ * ∫ t in (-1 : ℝ)..1, cePsi t * P.eval t) =
    (Polynomial.gegenbauerNormSq (1 / 2) n)⁻¹ * ∫ t in (-1 : ℝ)..1, ceH t * P.eval t
  rw [hint_cePsi, hint_ceH, mul_left_comm, show (n : ℝ) * ((n : ℝ) + 1) *
      ((∫ t in (-1 : ℝ)..0, (1 - 6 * t ^ 2) * P.eval t) + ∫ t in (0 : ℝ)..1, P.eval t) =
      ∫ t in (-1 : ℝ)..0, (12 - 36 * t ^ 2) * P.eval t by linarith]

private lemma integral_jacobiMeasure_half_eq (f : ℝ → ℝ) :
    ∫ t, f t ∂Polynomial.jacobiMeasure ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) - 1 / 2) =
      ∫ t in (-1 : ℝ)..1, f t := by
  rw [Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun t _ ↦ by
    rw [sub_self, Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul]

private lemma ceH_memLp :
    MemLp ceH 2 (Polynomial.jacobiMeasure ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) - 1 / 2)) := by
  have hceH_meas : Measurable ceH := Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  refine (Polynomial.memLp_two_jacobiMeasure_iff _ _ hceH_meas.aestronglyMeasurable).mpr ?_
  refine (integrableOn_const (C := (1296 : ℝ)) (by simp)).mono' ?_ ?_
  · have hw_fun : Polynomial.jacobiWeight ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) - 1 / 2) =
        fun _ ↦ 1 := funext fun t ↦ by simp [Polynomial.jacobiWeight_def]
    rw [hw_fun]
    exact (measurable_const.mul (hceH_meas.pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [sub_self, Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one,
      one_mul, Real.norm_eq_abs, abs_sq]
    dsimp only [ceH]; split_ifs with hlt
    · have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have habs : |12 - 36 * t ^ 2| ≤ 36 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
      nlinarith [sq_abs (12 - 36 * t ^ 2)]
    · norm_num

private lemma ceH_L2_inner_self :
    ⟪ceH_memLp.toLp ceH, ceH_memLp.toLp ceH⟫_ℝ = 576 / 5 := by
  rw [MeasureTheory.L2.inner_def]
  have h1 : ∫ t, inner ℝ (ceH_memLp.toLp ceH t) (ceH_memLp.toLp ceH t)
      ∂Polynomial.jacobiMeasure ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) - 1 / 2) =
      ∫ t, ceH t * ceH t
        ∂Polynomial.jacobiMeasure ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) - 1 / 2) := by
    refine integral_congr_ae ?_
    filter_upwards [ceH_memLp.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, RCLike.conj_to_real]
  rw [h1, integral_jacobiMeasure_half_eq]
  have hl := integral_neg_one_zero_eq_of_lt (f := fun t ↦ ceH t * ceH t)
    (by fun_prop : Continuous fun t : ℝ ↦ 144 - 864 * t ^ 2 + 1296 * t ^ 4)
    fun t ht ↦ by dsimp only [ceH]; rw [ite_eq_left ht]; ring
  have hr := integral_zero_one_eq_of_ge (f := fun t ↦ ceH t * ceH t) continuous_const
    fun t ht ↦ by dsimp only [ceH]; rw [ite_eq_right (not_lt.mpr ht), mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hl.1 hr.1, hl.2, hr.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ 144 * t - 288 * t ^ 3 + (1296 / 5) * t ^ 5)
    (f' := fun t : ℝ ↦ 144 - 864 * t ^ 2 + 1296 * t ^ 4) (a := -1) (b := 0)
    (fun t _ ↦ ((((hasDerivAt_id t).const_mul 144).sub
      ((hasDerivAt_pow 3 t).const_mul 288)).add
      ((hasDerivAt_pow 5 t).const_mul (1296 / 5))).congr_deriv (by norm_num; ring))
    ((by fun_prop : Continuous fun t : ℝ ↦
      144 - 864 * t ^ 2 + 1296 * t ^ 4).intervalIntegrable (-1) 0)
  rw [hftc]; norm_num

private lemma ceH_hilbertBasis_inner_sq (n : ℕ) :
    ⟪Polynomial.gegenbauerHilbertBasis ℝ (by norm_num : (0 : ℝ) < 1 / 2) n,
        ceH_memLp.toLp ceH⟫_ℝ ^ 2 =
      (2 / (2 * (n : ℝ) + 1)) * (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n) ^ 2 := by
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  rw [MeasureTheory.L2.inner_def]
  have h2 : ∫ t, inner ℝ (Polynomial.gegenbauerHilbertBasis ℝ hlam n t) (ceH_memLp.toLp ceH t)
      ∂Polynomial.jacobiMeasure ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) - 1 / 2) =
      (Real.sqrt (Polynomial.gegenbauerNormSq (1 / 2 : ℝ) n))⁻¹ *
        ∫ t, ceH t * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval t
          ∂Polynomial.jacobiMeasure ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) - 1 / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Polynomial.coeFn_gegenbauerHilbertBasis ℝ hlam n, ceH_memLp.coeFn_toLp]
      with t hbn hH
    rw [hbn, hH, RCLike.inner_apply, RCLike.conj_to_real, Algebra.algebraMap_self,
      RingHom.id_apply, Polynomial.orthonormalGegenbauerPoly_def, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring
  rw [h2, integral_jacobiMeasure_half_eq]
  have hcoeff : ∫ t in (-1 : ℝ)..1,
      ceH t * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval t =
      Polynomial.gegenbauerNormSq (1 / 2 : ℝ) n *
        Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n := by
    rw [Polynomial.gegenbauerCoeff_def]
    simp_rw [sub_self, Real.rpow_zero, mul_one]
    rw [mul_inv_cancel_left₀ (Polynomial.gegenbauerNormSq_pos hlam n).ne']
  rw [hcoeff, mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (Polynomial.gegenbauerNormSq_pos hlam n).le, ← gegenbauerNormSq_half n]
  field_simp [(Polynomial.gegenbauerNormSq_pos hlam n).ne']

private lemma hasSum_ceH_gegenbauerCoeff_sq :
    HasSum (fun n : ℕ ↦
      (1 / (2 * (n : ℝ) + 1)) * (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n) ^ 2) (288 / 5) := by
  have hhas := ((Polynomial.gegenbauerHilbertBasis ℝ
    (by norm_num : (0 : ℝ) < 1 / 2)).hasSum_inner_mul_inner
      (ceH_memLp.toLp ceH) (ceH_memLp.toLp ceH)).div_const 2
  rw [ceH_L2_inner_self, show (576 / 5 : ℝ) / 2 = 288 / 5 by norm_num] at hhas
  have hterm (n : ℕ) :
      (1 / (2 * (n : ℝ) + 1)) * (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n) ^ 2 =
        inner ℝ (ceH_memLp.toLp ceH)
            (Polynomial.gegenbauerHilbertBasis ℝ (by norm_num : (0 : ℝ) < 1 / 2) n) *
          inner ℝ (Polynomial.gegenbauerHilbertBasis ℝ (by norm_num : (0 : ℝ) < 1 / 2) n)
            (ceH_memLp.toLp ceH) / 2 := by
    nth_rw 1 [real_inner_comm]
    rw [← sq, ceH_hilbertBasis_inner_sq n]; ring
  exact hhas.congr_fun hterm

private lemma bessel_cePsi_bound :
    Summable (fun m : ℕ ↦
      ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)) ^ 2) ∧
    (∑' m : ℕ,
      ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)) ^ 2) ≤ 288 / 5 := by
  have hshift := (hasSum_nat_add_iff' (g := (288 / 5 : ℝ)) (f := fun n : ℕ ↦
      (1 / (2 * (n : ℝ) + 1)) * (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n) ^ 2) 1).mpr
    hasSum_ceH_gegenbauerCoeff_sq
  have hfun (m : ℕ) :
      (1 / (2 * (((m + 1 : ℕ) : ℝ)) + 1)) *
          (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH (m + 1)) ^ 2 =
        ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)) ^ 2 := by
    have hrel := gegenbauerCoeff_cePsi_mul_eq (m + 1)
    push_cast at hrel ⊢; rw [← hrel]; ring
  refine ⟨hshift.summable.congr fun m ↦ hfun m, ?_⟩
  have hle : ∑' m : ℕ,
      ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)) ^ 2 =
      288 / 5 - ∑ n ∈ Finset.range 1,
        (1 / (2 * (n : ℝ) + 1)) * (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n) ^ 2 := by
    rw [← hshift.tsum_eq]
    exact tsum_congr fun m ↦ (hfun m).symm
  rw [hle]
  linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.range 1) ↦
    mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) + 1))
      (sq_nonneg (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) ceH n))]

private lemma summable_abs_cePsi_mul_eval_one :
    Summable (fun n : ℕ ↦
      |Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi n| *
        (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval 1) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (abs_nonneg _) (by rw [eval_one_gegenbauerPoly_half]; positivity))
    (fun m ↦ ?_) (bessel_cePsi_bound.1.add summable_ceCoeff_succ)
  rw [eval_one_gegenbauerPoly_half, mul_one, ceCoeff_succ_eq]
  set A : ℝ := ((m : ℝ) + 1) * ((m : ℝ) + 2) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) *
    |Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)|
  set B : ℝ := Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2))
  have hpos1 : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
  have hpos2 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hAB : A * B = |Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)| := by
    dsimp only [A, B]; field_simp [hpos1.ne', (Real.sqrt_pos.mpr hpos2).ne']
  have hsq : A ^ 2 + B ^ 2 =
      ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)) ^ 2 +
      (2 * ((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    dsimp only [A, B]
    rw [mul_pow, div_pow, Real.sq_sqrt hpos2.le, sq_abs, div_pow, Real.sq_sqrt hpos2.le]
    push_cast; ring
  have hineq : 2 * (A * B) ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
  have hAB_nn : 0 ≤ A * B := by rw [hAB]; exact abs_nonneg _
  linarith [hAB, hsq]

private lemma gegenbauer_inner_sq_le_quadForm (n N : ℕ)
    (ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : Fin N → ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∑ i : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
        ⟪(ξ i : EuclideanSpace ℝ (Fin 3)), (e : EuclideanSpace ℝ (Fin 3))⟫) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, c i * c j *
        (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
          ⟪(ξ i : EuclideanSpace ℝ (Fin 3)), (ξ j : EuclideanSpace ℝ (Fin 3))⟫ := by
  set B : ℝ := ∑ i : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
    ⟪(ξ i : EuclideanSpace ℝ (Fin 3)), (e : EuclideanSpace ℝ (Fin 3))⟫
  let y : Option (Fin N) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun o ↦ o.elim e ξ
  let w : Option (Fin N) → ℝ := fun o ↦ o.elim (-B) c
  have hpsd := (TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp
    (posSemidef_gegenbauerPoly_sphere (d := 2) (by omega) n)).2 y w
  have hee : (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
      ⟪(e : EuclideanSpace ℝ (Fin 3)), (e : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e.2, one_pow,
      eval_one_gegenbauerPoly_half]
  simp only [star_trivial, Fintype.sum_option, Option.elim_none, Option.elim_some,
    show (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num, y, w] at hpsd
  have hcross1 :
      ∑ j : Fin N, (-B) * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
          ⟪(e : EuclideanSpace ℝ (Fin 3)), (ξ j : EuclideanSpace ℝ (Fin 3))⟫ * c j = -B ^ 2 := by
    rw [show -B ^ 2 = -B * B from by ring, show B = ∑ j : Fin N, c j *
        (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
          ⟪(ξ j : EuclideanSpace ℝ (Fin 3)), (e : EuclideanSpace ℝ (Fin 3))⟫ from rfl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (e : EuclideanSpace ℝ (Fin 3)) (ξ j : EuclideanSpace ℝ (Fin 3))]; ring
  have hcross2 :
      (∑ i : Fin N, (c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
          ⟪(ξ i : EuclideanSpace ℝ (Fin 3)), (e : EuclideanSpace ℝ (Fin 3))⟫ * (-B) +
        ∑ j : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
          ⟪(ξ i : EuclideanSpace ℝ (Fin 3)), (ξ j : EuclideanSpace ℝ (Fin 3))⟫ * c j)) =
      -B ^ 2 + ∑ i : Fin N, ∑ j : Fin N, c i * c j *
        (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval
          ⟪(ξ i : EuclideanSpace ℝ (Fin 3)), (ξ j : EuclideanSpace ℝ (Fin 3))⟫ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    · change B * (-B) = -B ^ 2; ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hee, hcross1, hcross2] at hpsd
  linarith

/-- `hemisphereCounterexampleFn` *is* positive definite on the closed upper hemisphere
`sphereQuadrant 2 3` ($\mathbb{S}^2_{3,+}$). -/
theorem isPosDefOnDomain_upperHemisphere_hemisphereCounterexampleFn :
    IsPosDefOnDomain
      (fun ξ η : sphereQuadrant 2 3 ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), (η.1 : EuclideanSpace ℝ (Fin 3))⟫)
      hemisphereCounterexampleFn := by
  rw [isPosDefOnDomain_iff_sum_nonneg fun ξ η ↦ real_inner_comm _ _]
  refine ⟨continuousOn_hemisphereCounterexampleFn, fun N ξ _ c ↦ ?_⟩
  let e2 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; norm_num⟩
  have hpsi_sum (i : Fin N) :
      HasSum (fun m : ℕ ↦
        Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1) *
          (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval
            ⟪(ξ i).1.1, (e2 : EuclideanSpace ℝ (Fin 3))⟫) 1 := by
    have hinner : ⟪(ξ i).1.1, (e2 : EuclideanSpace ℝ (Fin 3))⟫ = (ξ i).1.1 2 := by
      simp [e2, EuclideanSpace.inner_single_right]
    have hmem : (ξ i).1.1 2 ∈ Icc (-1 : ℝ) 1 := by
      have h := sphere_inner_mem_Icc (ξ i).1 e2; rwa [hinner] at h
    have hhas := Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly
      (by norm_num : (0 : ℝ) < 1 / 2) continuous_cePsi.continuousOn
      summable_abs_cePsi_mul_eval_one hmem
    rw [show cePsi ((ξ i).1.1 2) = 1 by dsimp only [cePsi]; rw [ite_eq_left ((ξ i).2 2 (by simp))],
      ← hasSum_nat_add_iff' 1, Finset.sum_range_one, gegenbauerCoeff_cePsi_zero, zero_mul,
      sub_zero] at hhas
    rwa [hinner]
  have hsum_c :
      HasSum (fun m : ℕ ↦
        Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1) *
          ∑ i : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval
            ⟪(ξ i).1.1, (e2 : EuclideanSpace ℝ (Fin 3))⟫) (∑ i : Fin N, c i) := by
    have hs := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ (hpsi_sum i).mul_left (c i)
    simp only [mul_one] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  let b1 (m : ℕ) : ℝ :=
    ((m : ℝ) + 1) * ((m : ℝ) + 2) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) *
      Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)
  let b2 (m : ℕ) : ℝ :=
    Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
      ∑ i : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval
        ⟪(ξ i).1.1, (e2 : EuclideanSpace ℝ (Fin 3))⟫
  have hprod (m : ℕ) :
      b1 m * b2 m = Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1) *
        ∑ i : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval
          ⟪(ξ i).1.1, (e2 : EuclideanSpace ℝ (Fin 3))⟫ := by
    dsimp only [b1, b2]
    field_simp [(by positivity : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≠ 0),
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1)).ne']
  have hb1_sum : Summable (fun m : ℕ ↦ b1 m ^ 2) ∧ (∑' m : ℕ, b1 m ^ 2) ≤ 288 / 5 := by
    rw [show (fun m : ℕ ↦ b1 m ^ 2) = fun m : ℕ ↦
        ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          (Polynomial.gegenbauerCoeff (1 / 2 : ℝ) cePsi (m + 1)) ^ 2 from
      funext fun m ↦ by
        dsimp only [b1]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow]]
    exact bessel_cePsi_bound
  have hb2_le (m : ℕ) :
      b2 m ^ 2 ≤ ceCoeff (m + 1) *
        ∑ i : Fin N, ∑ j : Fin N, c i * c j *
          (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval ⟪(ξ i).1.1, (ξ j).1.1⟫ := by
    rw [show b2 m ^ 2 = ceCoeff (m + 1) *
        (∑ i : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval
          ⟪(ξ i).1.1, (e2 : EuclideanSpace ℝ (Fin 3))⟫) ^ 2 from by
      dsimp only [b2]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ceCoeff_succ_eq]
      push_cast; ring]
    exact mul_le_mul_of_nonneg_left
      (gegenbauer_inner_sq_le_quadForm (m + 1) N (fun i ↦ (ξ i).1) c e2) (ceCoeff_succ_nonneg m)
  have hquad_hasSum :
      HasSum (fun m : ℕ ↦ ceCoeff (m + 1) *
          ∑ i : Fin N, ∑ j : Fin N, c i * c j *
            (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval ⟪(ξ i).1.1, (ξ j).1.1⟫)
        (∑ i : Fin N, ∑ j : Fin N, c i * hemisphereCounterexampleFn ⟪(ξ i).1.1, (ξ j).1.1⟫ * c j +
          (1 / 100) * (∑ i : Fin N, c i) ^ 2) := by
    have hhas_ceFn (i j : Fin N) :
        HasSum (fun m : ℕ ↦ ceCoeff (m + 1) *
            (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval ⟪(ξ i).1.1, (ξ j).1.1⟫)
          (hemisphereCounterexampleFn ⟪(ξ i).1.1, (ξ j).1.1⟫ + 1 / 100) := by
      have h0 := (Summable.of_norm_bounded summable_abs_ceCoeff_mul_eval_one fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (Polynomial.abs_gegenbauerPoly_eval_le_eval_one
          (by norm_num) n (sphere_inner_mem_Icc (ξ i).1 (ξ j).1)) (abs_nonneg _)).hasSum
      rw [← hemisphereCounterexampleFn_eq_ceCoeff, ← hasSum_nat_add_iff' 1,
        Finset.sum_range_one] at h0
      convert h0 using 2; simp [ceCoeff]; ring
    have hs : HasSum (fun m : ℕ ↦ ceCoeff (m + 1) *
        ∑ i : Fin N, ∑ j : Fin N, c i * c j *
          (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (m + 1)).eval ⟪(ξ i).1.1, (ξ j).1.1⟫)
        (∑ i : Fin N, ∑ j : Fin N,
          c i * c j * (hemisphereCounterexampleFn ⟪(ξ i).1.1, (ξ j).1.1⟫ + 1 / 100)) :=
      (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
        hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ (hhas_ceFn i j).mul_left (c i * c j)).congr_fun
        fun m ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hrhs_eq :
        ∑ i : Fin N, ∑ j : Fin N,
          c i * c j * (hemisphereCounterexampleFn ⟪(ξ i).1.1, (ξ j).1.1⟫ + 1 / 100) =
          (∑ i : Fin N, ∑ j : Fin N,
              c i * hemisphereCounterexampleFn ⟪(ξ i).1.1, (ξ j).1.1⟫ * c j) +
            (1 / 100) * (∑ i : Fin N, c i) ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [← hrhs_eq]
  have hb2_sum : Summable (fun m : ℕ ↦ b2 m ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hb2_le hquad_hasSum.summable
  have hcs_lim : (∑ i : Fin N, c i) ^ 2 ≤ (∑' m : ℕ, b1 m ^ 2) * ∑' m : ℕ, b2 m ^ 2 :=
    le_of_tendsto_of_tendsto ((hsum_c.congr_fun fun m ↦ hprod m).tendsto_sum_nat.pow 2)
      (hb1_sum.1.hasSum.tendsto_sum_nat.mul hb2_sum.hasSum.tendsto_sum_nat)
      (Eventually.of_forall fun M ↦ Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) b1 b2)
  have hquad_ge : (∑' m : ℕ, b2 m ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, c i * hemisphereCounterexampleFn ⟪(ξ i).1.1, (ξ j).1.1⟫ * c j +
        (1 / 100) * (∑ i : Fin N, c i) ^ 2 := by
    rw [← hquad_hasSum.tsum_eq]; exact hb2_sum.tsum_le_tsum hb2_le hquad_hasSum.summable
  have hcs_bound : (∑ i : Fin N, c i) ^ 2 ≤ (288 / 5) *
      (∑ i : Fin N, ∑ j : Fin N, c i * hemisphereCounterexampleFn ⟪(ξ i).1.1, (ξ j).1.1⟫ * c j +
        (1 / 100) * (∑ i : Fin N, c i) ^ 2) :=
    hcs_lim.trans (mul_le_mul hb1_sum.2 hquad_ge (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  linarith [sq_nonneg (∑ i : Fin N, c i)]

/-- `hemisphereCounterexampleFn` belongs to $\Phi(\mathbb{S}^2_{k,+})$ for every $1 \le k \le 3$
(in fact for every `k ≤ 3` by monotonicity `sphereQuadrant_mono`). -/
theorem isPosDefOnDomain_sphereQuadrant_hemisphereCounterexampleFn {k : ℕ} (hk : k ≤ 3) :
    IsPosDefOnDomain
      (fun ξ η : sphereQuadrant 2 k ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), (η.1 : EuclideanSpace ℝ (Fin 3))⟫)
      hemisphereCounterexampleFn :=
  isPosDefOnDomain_upperHemisphere_hemisphereCounterexampleFn.comp_map
    (fun ξ ↦ ⟨ξ.1, sphereQuadrant_mono 2 hk ξ.2⟩) fun _ _ ↦ rfl

/-- **Counterexample to unguarded necessity on $\mathbb{S}^2_{3,+}$**: there exists a continuous
function `f` on `[-1, 1]` that belongs to `Φ(𝕊^2_{3,+})` (positive definite on the closed upper
hemisphere), yet does not belong to `Φ(𝕊^2)` and has negative degree-0 Legendre--Gegenbauer
coefficient (`gegenbauerCoeff (1 / 2) f 0 < 0`). -/
theorem exists_posDefOnDomain_upperHemisphere_not_sphere :
    ∃ f : ℝ → ℝ,
      IsPosDefOnDomain
        (fun ξ η : sphereQuadrant 2 3 ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), (η.1 : EuclideanSpace ℝ (Fin 3))⟫) f ∧
      ¬ IsPosDefOnDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫) f ∧
      Polynomial.gegenbauerCoeff ((((2 : ℕ) : ℝ) - 1) / 2) f 0 < 0 :=
  ⟨hemisphereCounterexampleFn,
    isPosDefOnDomain_upperHemisphere_hemisphereCounterexampleFn,
    not_isPosDefOnDomain_sphere_hemisphereCounterexampleFn,
    by
      rw [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num,
        gegenbauerCoeff_hemisphereCounterexampleFn_zero]
      norm_num⟩

end HemisphereCounterexample

/-! ### Section 3: Strict positive definiteness on sphere quadrants -/

section StrictPosDefOnSphereQuadrants

/-- **Polynomial infinitude necessity on any infinite sphere subset**: for `2 ≤ d`, any infinite
subset `s ⊆ 𝕊^d`, and any `f ∈ Φ(𝕊^d)`, if `f` is strictly positive definite on `s`, then
`{n : ℕ | 0 < gegenbauerCoeff ((d - 1) / 2) f n}` is infinite. -/
theorem infinite_gegenbauerCoeff_pos_of_isStrictlyPosDefOnDomain_subset {d : ℕ} (hd : 2 ≤ d)
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} (hs : s.Infinite) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (hspd : IsStrictlyPosDefOnDomain
      (fun ξ η : s ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f) :
    {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  set E := EuclideanSpace ℝ (Fin (d + 1))
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S := hfin.toFinset
  let P : Polynomial ℝ := ∑ n ∈ S,
    Polynomial.C (Polynomial.gegenbauerCoeff lam f n) * Polynomial.gegenbauerPoly ℝ lam n
  have habs : Summable (fun n : ℕ ↦
      |Polynomial.gegenbauerCoeff lam f n| * (Polynomial.gegenbauerPoly ℝ lam n).eval 1) :=
    (Polynomial.summable_gegenbauerCoeff_mul_eval_one hlam hf hnn).congr fun n ↦ by
      rw [abs_of_nonneg (hnn n)]
  have hEq : ∀ t ∈ Icc (-1 : ℝ) 1, f t = P.eval t := fun t ht ↦ by
    have hhas := Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly hlam hf habs ht
    have hP_eq : P.eval t = ∑ n ∈ S,
        Polynomial.gegenbauerCoeff lam f n * (Polynomial.gegenbauerPoly ℝ lam n).eval t := by
      dsimp only [P]; rw [← Polynomial.coe_evalRingHom t, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [Polynomial.eval_mul, Polynomial.eval_C]
    rw [← hhas.tsum_eq, hP_eq, tsum_eq_sum]
    intro n hn
    have h0 : Polynomial.gegenbauerCoeff lam f n = 0 :=
      le_antisymm (le_of_not_gt fun hp ↦ hn (hfin.mem_toFinset.mpr hp)) (hnn n)
    simp [h0]
  let sE : Set E := ((↑) : sphere (0 : E) 1 → E) '' s
  have hspd_sE : Matrix.IsStrictlyPosDef (fun x y : sE ↦ P.eval ⟪(x : E), (y : E)⟫) := by
    let ι : sE ≃ s := (Equiv.Set.image ((↑) : sphere (0 : E) 1 → E) s Subtype.coe_injective).symm
    have hι (x : sE) : ((ι x).1 : E) = (x : E) :=
      congrArg Subtype.val ((Equiv.Set.image ((↑) : sphere (0 : E) 1 → E) s
        Subtype.coe_injective).apply_symm_apply x)
    have hker : (fun x y : sE ↦ P.eval ⟪(x : E), (y : E)⟫) =
        fun x y : sE ↦ f ⟪((ι x).1 : E), ((ι y).1 : E)⟫ := by
      ext x y
      rw [hι x, hι y]
      exact (hEq ⟪(x : E), (y : E)⟫
        (by rw [← hι x, ← hι y]; exact sphere_inner_mem_Icc (ι x).1 (ι y).1)).symm
    rw [hker]
    exact hspd.isStrictlyPosDef.comp_injective ι.injective
  exact not_isStrictlyPosDef_zonal_poly_of_infinite (hs.image Subtype.coe_injective.injOn) P hspd_sE

/-- **Antipode-free nodal strict positivity**: for `2 ≤ d`, `f` continuous on `[-1, 1]` with
`∀ n, 0 ≤ gegenbauerCoeff ((d - 1) / 2) f n` and infinitely many strictly positive coefficients,
every injective antipode-free configuration `ξ : Fin N → 𝕊^d` has positive-definite nodal matrix
`cosDistMatrix _ f ξ`. -/
theorem posDef_cosDistMatrix_sphere_of_antipodeFree {d N : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (hinf : {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite)
    {ξ : Fin N → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} (hξ : Function.Injective ξ)
    (hanti : ∀ i j : Fin N, (ξ i).1 ≠ -(ξ j).1) :
    (cosDistMatrix
      (fun u v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ξ).PosDef := by
  rw [cosDistMatrix_def]
  exact posDef_zonal_submatrix_of_antipodeFree hd hf hnn hinf hξ hanti

/-- **Strict positive definiteness on open sphere quadrants $\mathring{\mathbb{S}}^d_{k,+}$**:
for `2 ≤ d`, `k ≤ d + 1`, and `f ∈ Φ(𝕊^d)` (`hf`, `hnn`), `f ∈ SΦ(mathring{𝕊}^d_{k,+})`
if and only if `{n | 0 < gegenbauerCoeff ((d - 1) / 2) f n}` is infinite. -/
theorem isStrictlyPosDefOnDomain_openSphereQuadrant_iff {d k : ℕ} (hd : 2 ≤ d)
    (hk : k ≤ d + 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain
        (fun ξ η : openSphereQuadrant d k ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  refine ⟨infinite_gegenbauerCoeff_pos_of_isStrictlyPosDefOnDomain_subset hd
      (infinite_openSphereQuadrant (by omega : 1 ≤ d) k) hf hnn, fun hinf ↦ ?_⟩
  rw [isStrictlyPosDefOnDomain_def]
  refine ⟨hf, fun N ξ hξ ↦ ?_⟩
  rw [cosDistMatrix_def]
  exact posDef_zonal_submatrix_of_antipodeFree hd hf hnn hinf
    (Subtype.coe_injective.comp hξ) fun i j ↦ antipodeFree_openSphereQuadrant hk (ξ i) (ξ j)

/-- **Geodesic-distance strict positive definiteness on open sphere quadrants
$\mathring{\mathbb{S}}^d_{k,+}$**: for `2 ≤ d`, `k ≤ d + 1`, and `f ∈ Φ(𝕊^d)` (`hf`, `hnn`),
`f` is strictly positive definite on `openSphereQuadrant d k` with geodesic distance
`arccos ⟪ξ, η⟫` if and only if `{n | 0 < gegenbauerCoeff ((d - 1) / 2) f n}` is infinite. -/
theorem isStrictlyPosDefOnDistDomain_openSphereQuadrant_iff {d k : ℕ} (hd : 2 ≤ d)
    (hk : k ≤ d + 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDistDomain
        (fun ξ η : openSphereQuadrant d k ↦
          Real.arccos ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))),
            (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDistDomain_arccos_iff (cosDist := fun ξ η : openSphereQuadrant d k ↦
      ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
    fun ξ η ↦ sphere_inner_mem_Icc ξ.1 η.1]
  exact isStrictlyPosDefOnDomain_openSphereQuadrant_iff hd hk hf hnn

/-- **Strict positive definiteness on the closed positive orthant $\mathbb{S}^d_{1,+}$**:
for `2 ≤ d` and `f ∈ Φ(𝕊^d)` (`hf`, `hnn`), `f ∈ SΦ(𝕊^d_{1,+})` if and only if
`{n | 0 < gegenbauerCoeff ((d - 1) / 2) f n}` is infinite. -/
theorem isStrictlyPosDefOnDomain_sphereQuadrant_one_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain
        (fun ξ η : sphereQuadrant d 1 ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  refine ⟨infinite_gegenbauerCoeff_pos_of_isStrictlyPosDefOnDomain_subset hd
      (infinite_sphereQuadrant (by omega : 1 ≤ d) 1) hf hnn, fun hinf ↦ ?_⟩
  rw [isStrictlyPosDefOnDomain_def]
  refine ⟨hf, fun N ξ hξ ↦ ?_⟩
  rw [cosDistMatrix_def]
  exact posDef_zonal_submatrix_of_antipodeFree hd hf hnn hinf
    (Subtype.coe_injective.comp hξ) fun i j ↦ antipodeFree_sphereQuadrant_one d (ξ i) (ξ j)

/-- **Geodesic-distance strict positive definiteness on the closed positive orthant
$\mathbb{S}^d_{1,+}$**: for `2 ≤ d` and `f ∈ Φ(𝕊^d)` (`hf`, `hnn`), `f` is strictly positive
definite on `sphereQuadrant d 1` with geodesic distance `arccos ⟪ξ, η⟫` if and only if
`{n | 0 < gegenbauerCoeff ((d - 1) / 2) f n}` is infinite. -/
theorem isStrictlyPosDefOnDistDomain_sphereQuadrant_one_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDistDomain
        (fun ξ η : sphereQuadrant d 1 ↦
          Real.arccos ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))),
            (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDistDomain_arccos_iff (cosDist := fun ξ η : sphereQuadrant d 1 ↦
      ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
    fun ξ η ↦ sphere_inner_mem_Icc ξ.1 η.1]
  exact isStrictlyPosDefOnDomain_sphereQuadrant_one_iff hd hf hnn

private lemma exists_even_and_odd_gegenbauerCoeff_pos_of_pair {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n)
    (hpos_add : 0 < f 1 + f (-1)) (hpos_sub : 0 < f 1 - f (-1)) :
    (∃ n : ℕ, Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) ∧
      (∃ n : ℕ, Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) := by
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have habs : Summable (fun n : ℕ ↦
      |Polynomial.gegenbauerCoeff lam f n| * (Polynomial.gegenbauerPoly ℝ lam n).eval 1) :=
    (Polynomial.summable_gegenbauerCoeff_mul_eval_one hlam hf hnn).congr fun n ↦ by
      rw [abs_of_nonneg (hnn n)]
  have h1 := Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly hlam hf habs
    (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
  have hm1 := Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly hlam hf habs
    (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)
  constructor
  · by_contra hev; push Not at hev
    have hsum_zero : f 1 + f (-1) = 0 := by
      have h0 : (fun n : ℕ ↦
          Polynomial.gegenbauerCoeff lam f n * (Polynomial.gegenbauerPoly ℝ lam n).eval 1 +
            Polynomial.gegenbauerCoeff lam f n * (Polynomial.gegenbauerPoly ℝ lam n).eval (-1)) =
          fun _ ↦ (0 : ℝ) := funext fun n ↦ by
        rw [Polynomial.gegenbauerPoly_eval_neg]
        rcases Nat.even_or_odd n with hn | hn
        · simp [le_antisymm (hev n hn) (hnn n)]
        · rw [hn.neg_one_pow]; ring
      rw [← (h1.add hm1).tsum_eq, h0, tsum_zero]
    linarith
  · by_contra hod; push Not at hod
    have hsum_zero : f 1 - f (-1) = 0 := by
      have h0 : (fun n : ℕ ↦
          Polynomial.gegenbauerCoeff lam f n * (Polynomial.gegenbauerPoly ℝ lam n).eval 1 -
            Polynomial.gegenbauerCoeff lam f n * (Polynomial.gegenbauerPoly ℝ lam n).eval (-1)) =
          fun _ ↦ (0 : ℝ) := funext fun n ↦ by
        rw [Polynomial.gegenbauerPoly_eval_neg]
        rcases Nat.even_or_odd n with hn | hn
        · rw [hn.neg_one_pow]; ring
        · simp [le_antisymm (hod n hn) (hnn n)]
      rw [← (h1.sub hm1).tsum_eq, h0, tsum_zero]
    linarith

/-- **Repaired strict positive definiteness on $\mathbb{S}^d_{2,+}$ (`k = 2`)**: for `2 ≤ d` and
`f ∈ Φ(𝕊^d)` (`hf`, `hnn`), `f ∈ SΦ(𝕊^d_{2,+})` if and only if `{n | 0 < a_n}` is infinite,
at least one even coefficient is positive, and at least one odd coefficient is positive. -/
theorem isStrictlyPosDefOnDomain_sphereQuadrant_two_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain
        (fun ξ η : sphereQuadrant d 2 ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        (∃ n : ℕ, Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) ∧
        (∃ n : ℕ, Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let e₀ : sphere (0 : E) 1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; norm_num⟩
  constructor
  · intro hspd
    have hinf := infinite_gegenbauerCoeff_pos_of_isStrictlyPosDefOnDomain_subset hd
      (infinite_sphereQuadrant (by omega : 1 ≤ d) 2) hf hnn hspd
    let p₀ : sphereQuadrant d 2 := ⟨e₀, single_zero_mem_sphereQuadrant_of_two_le (le_refl 2)⟩
    let p₁ : sphereQuadrant d 2 :=
      ⟨⟨-e₀.1, by simp⟩, neg_single_zero_mem_sphereQuadrant_of_two_le (le_refl 2)⟩
    have hpne : p₀ ≠ p₁ := fun h ↦ by
      have h0 := congrArg (fun q : sphereQuadrant d 2 ↦ (q.1 : E) 0) h
      change (EuclideanSpace.single 0 (1 : ℝ) : E) 0 =
        (-EuclideanSpace.single 0 (1 : ℝ) : E) 0 at h0
      rw [PiLp.neg_apply, PiLp.single_apply, ite_eq_left rfl] at h0
      norm_num at h0
    have hpair_inj : Function.Injective ![p₀, p₁] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij hpne | exact absurd hij.symm hpne
    have hpair_pos (c₁ : ℝ) (hc : ![1, c₁] ≠ 0) :
        0 < f 1 + c₁ * (f (-1) + f (-1)) + c₁ * (c₁ * f 1) := by
      have hq := ((isStrictlyPosDefOnDomain_iff_sum_pos fun ξ η ↦
        real_inner_comm _ _).mp hspd).2 2 ![p₀, p₁] hpair_inj ![1, c₁] hc
      have he00 : ⟪(p₀.1 : E), (p₀.1 : E)⟫ = 1 := by simp [p₀, e₀]
      have he01 : ⟪(p₀.1 : E), (p₁.1 : E)⟫ = -1 := by simp [p₀, p₁, e₀]
      have he10 : ⟪(p₁.1 : E), (p₀.1 : E)⟫ = -1 := by simp [p₀, p₁, e₀]
      have he11 : ⟪(p₁.1 : E), (p₁.1 : E)⟫ = 1 := by simp [p₁, e₀]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he00, he01, he10,
        he11, one_mul, mul_one] at hq
      linarith
    have hpos_add : 0 < f 1 + f (-1) := by
      linarith [hpair_pos 1 (fun h ↦ by simpa using congrFun h 0)]
    have hpos_sub : 0 < f 1 - f (-1) := by
      linarith [hpair_pos (-1) (fun h ↦ by simpa using congrFun h 0)]
    exact ⟨hinf, exists_even_and_odd_gegenbauerCoeff_pos_of_pair hd hf hnn hpos_add hpos_sub⟩
  · rintro ⟨hinf, hev, hod⟩
    rw [isStrictlyPosDefOnDomain_def]
    refine ⟨hf, fun N ξ hξ ↦ ?_⟩
    rw [cosDistMatrix_def]
    exact posDef_zonal_submatrix_of_atMostOneAntipodalPair hd hf hnn hinf hev hod
      e₀ (Subtype.coe_injective.comp hξ) fun i j hij ↦
        atMostOneAntipodalPair_sphereQuadrant_two (ξ i) (ξ j) hij

/-- **Repaired strict positive definiteness on $\mathbb{S}^d_{k,+}$ (`3 ≤ k ≤ d + 1`)**:
for `2 ≤ d`, `3 ≤ k`, and `f ∈ Φ(𝕊^d)` (`hf`, `hnn`), `f ∈ SΦ(𝕊^d_{k,+})` if and only if `f` has
infinitely many positive even and infinitely many positive odd Fourier--Gegenbauer coefficients (the
full Chen--Menegatto--Sun condition on $\mathbb{S}^d$). -/
theorem isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le {d k : ℕ} (hd : 2 ≤ d)
    (hk : 3 ≤ k) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain
        (fun ξ η : sphereQuadrant d k ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  refine ⟨fun hspd ↦ infinite_even_and_odd_gegenbauerCoeff_of_isStrictlyPosDef_on_equator hd hf hnn
      (fun θ ↦ equatorCircle_mem_sphereQuadrant hd hk θ) hspd.isStrictlyPosDef, fun ⟨hev, hod⟩ ↦ ?_⟩
  have hspd_sphere := (isStrictlyPosDef_zonal_sphere_iff hd hf).mpr ⟨hnn, hev, hod⟩
  rw [isStrictlyPosDefOnDomain_def]
  refine ⟨hf, fun N ξ hξ ↦ ?_⟩
  rw [cosDistMatrix_def]
  exact hspd_sphere.posDef_submatrix (Subtype.coe_injective.comp hξ)

end StrictPosDefOnSphereQuadrants

/-! ### Section 4: Positive, negative, and `k`-separation witnesses -/

section Witnesses

/-- **Positive witness on every $\mathbb{S}^d_{k,+}$ (`2 ≤ d`)**: `t ↦ Real.exp t` lies in
`SΦ(𝕊^d_{k,+})` for every `k : ℕ`. -/
theorem isStrictlyPosDefOnDomain_exp_sphereQuadrant {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    IsStrictlyPosDefOnDomain
      (fun ξ η : sphereQuadrant d k ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      Real.exp := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hpos (n : ℕ) : 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) Real.exp n :=
    Polynomial.gegenbauerCoeff_exp_pos hlam n
  have hspd_sphere : Matrix.IsStrictlyPosDef
      (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        Real.exp ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
    refine (isStrictlyPosDef_zonal_sphere_iff hd Real.continuous_exp.continuousOn).mpr
      ⟨fun n ↦ (hpos n).le, ?_, ?_⟩
    · exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun m : ℕ ↦
        ⟨2 * m, ⟨even_two_mul m, hpos (2 * m)⟩⟩)
        fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)
    · exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun m : ℕ ↦
        ⟨2 * m + 1, ⟨⟨m, rfl⟩, hpos (2 * m + 1)⟩⟩)
        fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)
  rw [isStrictlyPosDefOnDomain_def]
  refine ⟨Real.continuous_exp.continuousOn, fun N ξ hξ ↦ ?_⟩
  rw [cosDistMatrix_def]
  exact hspd_sphere.posDef_submatrix (Subtype.coe_injective.comp hξ)

private lemma gegenbauerCoeff_cosh_two_mul_pos {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    0 < Polynomial.gegenbauerCoeff lam Real.cosh (2 * m) := by
  have hcosh : Real.cosh = fun t ↦ (1 / 2 : ℝ) * (Real.exp t + Real.exp (-t)) := by
    ext t; rw [Real.cosh_eq]; ring
  have hint1 := (Polynomial.intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
    Real.continuous_exp.continuousOn).congr fun t _ ↦ mul_comm _ _
  have hint2 := (Polynomial.intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).continuousOn).congr
      fun t _ ↦ mul_comm _ _
  have hneg_eq : Polynomial.gegenbauerCoeff lam (fun t ↦ Real.exp (-t)) (2 * m) =
      Polynomial.gegenbauerCoeff lam Real.exp (2 * m) := by
    rw [Polynomial.gegenbauerCoeff_def, Polynomial.gegenbauerCoeff_def]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun t ↦ Real.exp t * (Polynomial.gegenbauerPoly ℝ lam (2 * m)).eval t *
        (1 - t ^ 2) ^ (lam - 1 / 2))
    rw [show -(-1 : ℝ) = 1 by norm_num, show -(1 : ℝ) = -1 by norm_num] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Polynomial.gegenbauerPoly_eval_neg, (even_two_mul m).neg_one_pow, one_mul, neg_sq]
  rw [hcosh, Polynomial.gegenbauerCoeff_const_mul,
    Polynomial.gegenbauerCoeff_add (lam := lam) (f := Real.exp) (g := fun t ↦ Real.exp (-t))
      hint1 hint2, hneg_eq]
  linarith [Polynomial.gegenbauerCoeff_exp_pos hlam (2 * m)]

private lemma gegenbauerCoeff_cosh_nonneg {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 ≤ Polynomial.gegenbauerCoeff lam Real.cosh n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hod
  · rw [← two_mul]; exact (gegenbauerCoeff_cosh_two_mul_pos hlam m).le
  · rw [Polynomial.gegenbauerCoeff_eq_zero_of_even_odd lam (fun t _ ↦ Real.cosh_neg t) hod]

private lemma infinite_gegenbauerCoeff_cosh {lam : ℝ} (hlam : 0 < lam) :
    {n : ℕ | 0 < Polynomial.gegenbauerCoeff lam Real.cosh n}.Infinite :=
  Set.infinite_coe_iff.mp (Infinite.of_injective (fun m : ℕ ↦
    ⟨2 * m, gegenbauerCoeff_cosh_two_mul_pos hlam m⟩)
    fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega)

/-- **Counterexample to strict positive definiteness on closed quadrants for `2 ≤ k`**: for any
`d ≥ 2` and `k ≥ 2`, `Real.cosh` belongs to `Φ(𝕊^d)` and has infinitely many strictly positive
Fourier--Gegenbauer coefficients, yet is *not* strictly positive definite on the closed sphere
quadrant `sphereQuadrant d k` because `±e₀ ∈ sphereQuadrant d k`. -/
theorem not_isStrictlyPosDefOnDomain_cosh_sphereQuadrant_of_two_le {d k : ℕ} (hd : 2 ≤ d)
    (hk : 2 ≤ k) :
    IsPosDefOnDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        Real.cosh ∧
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) Real.cosh n}.Infinite ∧
      ¬ IsStrictlyPosDefOnDomain
        (fun ξ η : sphereQuadrant d k ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        Real.cosh := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  refine ⟨?_, infinite_gegenbauerCoeff_cosh hlam, fun hspd ↦ ?_⟩
  · exact (isPosDefOnDomain_iff_posSemidef _ _).mpr
      ⟨Real.continuous_cosh.continuousOn,
       (posSemidef_zonal_sphere_iff hd Real.continuous_cosh.continuousOn).mpr
         (gegenbauerCoeff_cosh_nonneg hlam)⟩
  · let p₀ : sphereQuadrant d k :=
      ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩, single_zero_mem_sphereQuadrant_of_two_le hk⟩
    let p₁ : sphereQuadrant d k :=
      ⟨⟨-EuclideanSpace.single 0 (1 : ℝ), by simp⟩, neg_single_zero_mem_sphereQuadrant_of_two_le hk⟩
    have hpne : p₀ ≠ p₁ := fun h ↦ by
      have h0 := congrArg (fun q : sphereQuadrant d k ↦ (q.1 : E) 0) h
      dsimp only [p₀, p₁] at h0; simp at h0; norm_num at h0
    have hpair_inj : Function.Injective ![p₀, p₁] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij hpne | exact absurd hij.symm hpne
    have hq := ((isStrictlyPosDefOnDomain_iff_sum_pos fun ξ η ↦
      real_inner_comm _ _).mp hspd).2 2 ![p₀, p₁] hpair_inj ![1, -1]
      (fun h ↦ by simpa using congrFun h 0)
    have he00 : ⟪(p₀.1 : E), (p₀.1 : E)⟫ = 1 := by simp [p₀]
    have he01 : ⟪(p₀.1 : E), (p₁.1 : E)⟫ = -1 := by simp [p₀, p₁]
    have he10 : ⟪(p₁.1 : E), (p₀.1 : E)⟫ = -1 := by simp [p₀, p₁]
    have he11 : ⟪(p₁.1 : E), (p₁.1 : E)⟫ = 1 := by simp [p₁]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he00, he01, he10,
      he11, Real.cosh_neg, one_mul, mul_one, mul_neg, neg_mul, neg_neg] at hq
    linarith

/-- **Positive `k = 1` witness**: `Real.cosh` is strictly positive definite on the closed positive
orthant `sphereQuadrant d 1` for every `2 ≤ d`. -/
theorem isStrictlyPosDefOnDomain_cosh_sphereQuadrant_one {d : ℕ} (hd : 2 ≤ d) :
    IsStrictlyPosDefOnDomain
      (fun ξ η : sphereQuadrant d 1 ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      Real.cosh := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  exact (isStrictlyPosDefOnDomain_sphereQuadrant_one_iff hd Real.continuous_cosh.continuousOn
    (gegenbauerCoeff_cosh_nonneg hlam)).mpr (infinite_gegenbauerCoeff_cosh hlam)

/-- **Positive open-quadrant witness**: `Real.cosh` is strictly positive definite on
`openSphereQuadrant d k` for every `2 ≤ d` and `k ≤ d + 1`. -/
theorem isStrictlyPosDefOnDomain_cosh_openSphereQuadrant {d k : ℕ} (hd : 2 ≤ d) (hk : k ≤ d + 1) :
    IsStrictlyPosDefOnDomain
      (fun ξ η : openSphereQuadrant d k ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      Real.cosh := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  exact (isStrictlyPosDefOnDomain_openSphereQuadrant_iff hd hk Real.continuous_cosh.continuousOn
    (gegenbauerCoeff_cosh_nonneg hlam)).mpr (infinite_gegenbauerCoeff_cosh hlam)

/-- **Separation witness between `k = 2` and `3 ≤ k`**: the profile `t ↦ t + Real.cosh t` belongs
to `SΦ(𝕊^3_{2,+})` yet fails `SΦ(𝕊^3_{3,+})` because it has only a single positive odd
Fourier--Gegenbauer coefficient (`n = 1`). -/
theorem add_cosh_sphereQuadrant_witness :
    let f : ℝ → ℝ := fun t ↦ t + Real.cosh t
    IsStrictlyPosDefOnDomain
        (fun ξ η : sphereQuadrant 3 2 ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), (η.1 : EuclideanSpace ℝ (Fin 4))⟫) f ∧
      ¬ IsStrictlyPosDefOnDomain
        (fun ξ η : sphereQuadrant 3 3 ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), (η.1 : EuclideanSpace ℝ (Fin 4))⟫) f := by
  intro f
  have hlam : (0 : ℝ) < (((3 : ℕ) : ℝ) - 1) / 2 := by norm_num
  have hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1) := by fun_prop
  have hid_eq : (fun t : ℝ ↦ t) =
      fun t ↦ (1 / (2 * ((((3 : ℕ) : ℝ) - 1) / 2))) *
        (Polynomial.gegenbauerPoly ℝ ((((3 : ℕ) : ℝ) - 1) / 2) 1).eval t := by
    ext t
    rw [Polynomial.gegenbauerPoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num]
    ring
  have hid_coeff (n : ℕ) :
      Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) (fun t : ℝ ↦ t) n =
        if 1 = n then 1 / 2 else 0 := by
    rw [hid_eq, Polynomial.gegenbauerCoeff_const_mul,
      Polynomial.gegenbauerCoeff_gegenbauerPoly hlam]
    split_ifs <;> norm_num
  have h1' : IntervalIntegrable
      (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (((((3 : ℕ) : ℝ) - 1) / 2) - 1 / 2)) volume (-1) 1 := by
    refine (Polynomial.intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
      continuous_id.continuousOn).congr fun t _ ↦ ?_
    change (1 - t ^ 2) ^ (((((3 : ℕ) : ℝ) - 1) / 2) - 1 / 2) * t = _
    ring
  have h2' : IntervalIntegrable
      (fun t : ℝ ↦ Real.cosh t * (1 - t ^ 2) ^ (((((3 : ℕ) : ℝ) - 1) / 2) - 1 / 2))
      volume (-1) 1 := by
    refine (Polynomial.intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
      Real.continuous_cosh.continuousOn).congr fun t _ ↦ ?_
    ring
  have hf_coeff (n : ℕ) :
      Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) f n =
        (if 1 = n then (1 / 2 : ℝ) else 0) +
          Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) Real.cosh n := by
    rw [show f = fun t ↦ (fun u : ℝ ↦ u) t + Real.cosh t from rfl,
      Polynomial.gegenbauerCoeff_add _ h1' h2' n, hid_coeff n]
  have hf_nn (n : ℕ) : 0 ≤ Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) f n := by
    rw [hf_coeff n]
    exact add_nonneg (by split_ifs <;> norm_num) (gegenbauerCoeff_cosh_nonneg hlam n)
  have hf_inf :
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) f n}.Infinite := by
    refine (infinite_gegenbauerCoeff_cosh hlam).mono fun n hn ↦ ?_
    change 0 < Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) f n
    change 0 < Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) Real.cosh n at hn
    rw [hf_coeff n]
    linarith [show (0 : ℝ) ≤ if 1 = n then 1 / 2 else 0 by split_ifs <;> norm_num]
  refine ⟨(isStrictlyPosDefOnDomain_sphereQuadrant_two_iff (d := 3) (by omega) hf_cont hf_nn).mpr
      ⟨hf_inf, ⟨0, Even.zero, by
          rw [hf_coeff 0]
          simp only [one_ne_zero, ↓reduceIte, zero_add]
          exact gegenbauerCoeff_cosh_two_mul_pos hlam 0⟩,
        ⟨1, odd_one, by
          rw [hf_coeff 1]
          simp only [↓reduceIte]
          linarith [gegenbauerCoeff_cosh_nonneg hlam 1]⟩⟩, ?_⟩
  rw [isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le (d := 3) (k := 3) (by omega)
    (by omega) hf_cont hf_nn]
  rintro ⟨-, hod_inf⟩
  have hsub : {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff ((((3 : ℕ) : ℝ) - 1) / 2) f n} ⊆
      {1} := fun n ⟨hn_od, hn_pos⟩ ↦ by
    rw [Set.mem_singleton_iff]
    by_contra hne
    rw [hf_coeff n, ite_eq_right (Ne.symm hne), zero_add,
      Polynomial.gegenbauerCoeff_eq_zero_of_even_odd _ (fun t _ ↦ Real.cosh_neg t) hn_od] at hn_pos
    linarith
  exact hod_inf.not_finite ((Set.finite_singleton 1).subset hsub)

end Witnesses

end Papers.arxiv_2204_05696

end
