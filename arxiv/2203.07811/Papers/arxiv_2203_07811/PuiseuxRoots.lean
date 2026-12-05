module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Ran, Michal Wojtylak, "Global
   properties of eigenvalues of parametric rank one perturbations for unstructured and
   structured matrices II", arXiv:2203.07811, https://arxiv.org/abs/2203.07811. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2203_07811.Preliminaries

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.LocalNormalForm

/-!
# Puiseux Expansion and Monodromy at Finite Roots

This module formalizes the local Puiseux expansion of eigenvalues of parametric rank-one
perturbations $B(\tau) = A + \tau u v^*$ converging to a root $\zeta$ of $p_{uv}(\lambda)$ of
multiplicity $k \ge 1$ outside the roots of the minimal polynomial $m_A(\lambda)$, together with
the local closed-curve asymptotic parametrization and cyclic monodromy around $\zeta$.

## Main declarations

- `Papers.arxiv_2203_07811.puiseuxRootCoeffOne`,
  `Papers.arxiv_2203_07811.puiseuxRootCoeffOne_def`,
  `Papers.arxiv_2203_07811.puiseuxRootCoeffOne_pow`,
  `Papers.arxiv_2203_07811.puiseuxRootCoeffOne_ne_zero`:
  first Puiseux coefficient $b_1(\zeta) = a_{k+1}(\zeta)^{-1/k}$ and its $k$-th power and
  nonvanishing properties.
- `Papers.arxiv_2203_07811.puiseuxRootCoeffTwoWith`,
  `Papers.arxiv_2203_07811.puiseuxRootCoeffTwoWith_def`,
  `Papers.arxiv_2203_07811.puiseuxRootCoeffTwo`,
  `Papers.arxiv_2203_07811.puiseuxRootCoeffTwo_def`,
  `Papers.arxiv_2203_07811.puiseuxRootCoeffTwo_eq_cpow`:
  second Puiseux coefficient
  $b_2(\zeta) = -\frac{1}{k}\frac{b_1^2 a_{k+2}(\zeta)}{a_{k+1}(\zeta)}$
  and its alternative power representation.
- `Papers.arxiv_2203_07811.analyticOrderAt_resolventForm_eq`,
  `Papers.arxiv_2203_07811.resolventMoment_succ_eq_zero_of_lt`,
  `Papers.arxiv_2203_07811.resolventMoment_succ_ne_zero`:
  exact vanishing order $k$ of the scalar resolvent form $Q(\lambda)$ at $\zeta$, vanishing of
  the lower resolvent moments $a_1(\zeta), \dots, a_k(\zeta)$, and nonvanishing of $a_{k+1}(\zeta)$.
- `Papers.arxiv_2203_07811.exists_puiseux_branch_at_root`:
  holomorphic uniformizing branch $\Lambda(w)$ near $w = 0$ inverting $Q(\Lambda(w)) = w^k$ with
  two-term Taylor expansion $\zeta - b_1(\zeta) w - b_2(\zeta) w^2 + O(w^3)$ and local
  surjectivity onto a neighborhood of $\zeta$.
- `Papers.arxiv_2203_07811.exists_eigenvalues_puiseux_at_root`:
  the $k$ distinct eigenvalues $\lambda_j(\tau)$ of $A + \tau u v^*$ converging to $\zeta$ as
  $\tau \to \infty$ with their $O(\|\tau\|^{-3/k})$ Puiseux expansion.
- `Papers.arxiv_2203_07811.exists_root_curve_asymptotic`,
  `Papers.arxiv_2203_07811.polar_monodromy_at_root`:
  closed-curve parametrization $\gamma_t(\theta)$ of eigenvalues near $\zeta$ for
  $\tau = t e^{i\theta}$ with uniform $O(t^{-3/k})$ error and cyclic monodromy
  $\lambda_j(t e^{i\theta}) \to \lambda_{j+1}(t)$ as $\theta \to 2\pi$.

## Source correspondence

Corresponds to Theorem 1(iv), Corollary 1 (local curves around finite roots), and the concluding
monodromy remark in Section 2 of
`Erratum_2021_12_13_arXiv_version.tex` (arXiv:2203.07811).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Polynomial Real
open scoped Matrix

namespace Papers.arxiv_2203_07811

section PuiseuxCoefficients

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First Puiseux coefficient `b₁(ζ) = a_{k+1}(ζ) ^ (-1 / k)` at a root `ζ` of multiplicity `k`. -/
noncomputable def puiseuxRootCoeffOne (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ) : ℂ :=
  (resolventMoment A u v ζ (k + 1)) ^ (-(1 : ℂ) / (k : ℂ))

/-- Defining formula for `puiseuxRootCoeffOne`. -/
theorem puiseuxRootCoeffOne_def (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ) :
    puiseuxRootCoeffOne A u v ζ k = (resolventMoment A u v ζ (k + 1)) ^ (-(1 : ℂ) / (k : ℂ)) :=
  rfl

private lemma cpow_nat_pow (z w : ℂ) (m : ℕ) : (z ^ w) ^ m = z ^ (w * (m : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases m with _ | m
    · simp
    · by_cases hw : w = 0
      · simp [hw]
      · have hmul : w * ((m + 1 : ℕ) : ℂ) ≠ 0 :=
          mul_ne_zero hw (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        rw [Complex.zero_cpow hw, zero_pow (Nat.succ_ne_zero m), Complex.zero_cpow hmul]
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    congr 1
    ring

private lemma cpow_ne_zero_of_ne {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]
  exact Complex.exp_ne_zero _

/-- The `k`-th power of `puiseuxRootCoeffOne A u v ζ k` equals `(resolventMoment A u v ζ (k + 1))⁻¹`
when `0 < k` and `resolventMoment A u v ζ (k + 1) ≠ 0`. -/
theorem puiseuxRootCoeffOne_pow (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ)
    (hk : 0 < k) (ha : resolventMoment A u v ζ (k + 1) ≠ 0) :
    puiseuxRootCoeffOne A u v ζ k ^ k = (resolventMoment A u v ζ (k + 1))⁻¹ := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [puiseuxRootCoeffOne_def, cpow_def_of_ne_zero ha, ← Complex.exp_nat_mul]
  have hexp : (k : ℂ) * (Complex.log (resolventMoment A u v ζ (k + 1)) * (-(1 : ℂ) / (k : ℂ))) =
      -Complex.log (resolventMoment A u v ζ (k + 1)) := by
    field_simp
  rw [hexp, Complex.exp_neg, Complex.exp_log ha]

/-- When `resolventMoment A u v ζ (k + 1) ≠ 0`, `puiseuxRootCoeffOne A u v ζ k` is nonzero. -/
theorem puiseuxRootCoeffOne_ne_zero (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ)
    (ha : resolventMoment A u v ζ (k + 1) ≠ 0) :
    puiseuxRootCoeffOne A u v ζ k ≠ 0 :=
  cpow_ne_zero_of_ne ha _

/-- Second Puiseux coefficient at `ζ` expressed as a function of a choice `b₁` of the first
coefficient: `-(1 / k) * (b₁ ^ 2 * a_{k+2}(ζ) / a_{k+1}(ζ))`. -/
noncomputable def puiseuxRootCoeffTwoWith (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ)
    (b₁ : ℂ) : ℂ :=
  -(1 / (k : ℂ)) * (b₁ ^ 2 * resolventMoment A u v ζ (k + 2) / resolventMoment A u v ζ (k + 1))

/-- Defining formula for `puiseuxRootCoeffTwoWith`. -/
theorem puiseuxRootCoeffTwoWith_def (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ) (b₁ : ℂ) :
    puiseuxRootCoeffTwoWith A u v ζ k b₁ =
      -(1 / (k : ℂ)) *
        (b₁ ^ 2 * resolventMoment A u v ζ (k + 2) / resolventMoment A u v ζ (k + 1)) :=
  rfl

/-- Principal second Puiseux coefficient `b₂(ζ) = puiseuxRootCoeffTwoWith A u v ζ k b₁(ζ)`. -/
noncomputable def puiseuxRootCoeffTwo (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ) : ℂ :=
  puiseuxRootCoeffTwoWith A u v ζ k (puiseuxRootCoeffOne A u v ζ k)

/-- Defining formula for `puiseuxRootCoeffTwo`. -/
theorem puiseuxRootCoeffTwo_def (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ) :
    puiseuxRootCoeffTwo A u v ζ k =
      puiseuxRootCoeffTwoWith A u v ζ k (puiseuxRootCoeffOne A u v ζ k) :=
  rfl

/-- Alternative complex-power formula for `puiseuxRootCoeffTwo` in terms of `a_{k+1}(ζ)` and
`a_{k+2}(ζ)`. -/
theorem puiseuxRootCoeffTwo_eq_cpow (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (k : ℕ)
    (hk : 0 < k) (ha : resolventMoment A u v ζ (k + 1) ≠ 0) :
    puiseuxRootCoeffTwo A u v ζ k =
      -(1 / (k : ℂ)) *
        (resolventMoment A u v ζ (k + 2) /
          (resolventMoment A u v ζ (k + 1)) ^ (1 + (2 : ℂ) / (k : ℂ))) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  set a₁ := resolventMoment A u v ζ (k + 1)
  set a₂ := resolventMoment A u v ζ (k + 2)
  change -(1 / (k : ℂ)) * ((a₁ ^ (-(1 : ℂ) / (k : ℂ))) ^ 2 * a₂ / a₁) =
    -(1 / (k : ℂ)) * (a₂ / a₁ ^ (1 + (2 : ℂ) / (k : ℂ)))
  have hsq : (a₁ ^ (-(1 : ℂ) / (k : ℂ))) ^ 2 = (a₁ ^ ((2 : ℂ) / (k : ℂ)))⁻¹ := by
    rw [cpow_nat_pow, Nat.cast_ofNat]
    have hexp : -(1 : ℂ) / (k : ℂ) * 2 = -((2 : ℂ) / (k : ℂ)) := by ring
    rw [hexp, Complex.cpow_neg]
  have hpow : a₁ ^ (1 + (2 : ℂ) / (k : ℂ)) = a₁ * a₁ ^ ((2 : ℂ) / (k : ℂ)) := by
    rw [Complex.cpow_add _ _ ha, Complex.cpow_one]
  have hp2 : a₁ ^ ((2 : ℂ) / (k : ℂ)) ≠ 0 := cpow_ne_zero_of_ne ha _
  rw [hsq, hpow]
  field_simp

end PuiseuxCoefficients

section OrderAndBranch

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eval_charpoly_eq_det (A : Matrix n n ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • (1 : Matrix n n ℂ) - A).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  obtain rfl | hij := eq_or_ne i j <;> simp [*]

private lemma analyticOrderAt_poly_eval (P : ℂ[X]) (hP : P ≠ 0) (z₀ : ℂ) :
    analyticOrderAt (fun z ↦ P.eval z) z₀ = (P.rootMultiplicity z₀ : ℕ∞) := by
  obtain ⟨R, hfac, hndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z₀
  have hR_ne : (fun z : ℂ ↦ R.eval z) z₀ ≠ 0 :=
    fun hroot ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr hroot)
  have hR : AnalyticAt ℂ (fun z : ℂ ↦ R.eval z) z₀ := by
    simpa using (analyticAt_id (𝕜 := ℂ) (z := z₀)).aeval_polynomial R
  have hR0 : analyticOrderAt (fun z : ℂ ↦ R.eval z) z₀ = 0 :=
    hR.analyticOrderAt_eq_zero.mpr hR_ne
  have hpow_an : AnalyticAt ℂ ((· - z₀) ^ P.rootMultiplicity z₀) z₀ :=
    (analyticAt_id.sub analyticAt_const).pow _
  have hpow : analyticOrderAt ((· - z₀) ^ P.rootMultiplicity z₀) z₀ =
      (P.rootMultiplicity z₀ : ℕ∞) :=
    analyticOrderAt_centeredMonomial
  have heq : (fun z ↦ P.eval z) =
      ((· - z₀) ^ P.rootMultiplicity z₀) * (fun z ↦ R.eval z) := by
    ext z
    conv_lhs => rw [hfac]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, Pi.mul_apply, Pi.pow_apply]
  rw [heq, analyticOrderAt_mul hpow_an hR, hpow, hR0, add_zero]

/-- If `ζ` is a root of `perturbPoly A u v` of multiplicity `k ≥ 1` and `(minpoly ℂ A).eval ζ ≠ 0`,
then `resolventForm A u v` has analytic order `k` at `ζ`. -/
theorem analyticOrderAt_resolventForm_eq (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mult : (perturbPoly A u v).rootMultiplicity ζ = k)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0) :
    analyticOrderAt (resolventForm A u v) ζ = (k : ℕ∞) := by
  have hp_ne : perturbPoly A u v ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.rootMultiplicity_zero] at hk_mult
    omega
  have hζ : ζ ∉ spectrum ℂ A := notMem_spectrum_of_eval_minpoly_ne_zero A hmin
  have hQ : AnalyticAt ℂ (resolventForm A u v) ζ := analyticAt_resolventForm A u v hζ
  have hm_an : AnalyticAt ℂ (fun z : ℂ ↦ (minpoly ℂ A).eval z) ζ := by
    simpa using (analyticAt_id (𝕜 := ℂ) (z := ζ)).aeval_polynomial (minpoly ℂ A)
  have hm0 : analyticOrderAt (fun z : ℂ ↦ (minpoly ℂ A).eval z) ζ = 0 :=
    hm_an.analyticOrderAt_eq_zero.mpr hmin
  have hev : (fun z ↦ (perturbPoly A u v).eval z) =ᶠ[nhds ζ]
      ((fun z ↦ (minpoly ℂ A).eval z) * resolventForm A u v) := by
    filter_upwards [(isOpen_compl_spectrum A).mem_nhds hζ] with z hz
    exact eval_perturbPoly_eq_mul_resolventForm A u v hz
  have hord := analyticOrderAt_congr hev
  rw [analyticOrderAt_poly_eval (perturbPoly A u v) hp_ne ζ, hk_mult,
    analyticOrderAt_mul hm_an hQ, hm0, zero_add] at hord
  exact hord.symm

/-- If `ζ` is a root of `perturbPoly A u v` of multiplicity `k ≥ 1` and `(minpoly ℂ A).eval ζ ≠ 0`,
then `resolventMoment A u v ζ (m + 1) = 0` for all `m < k`. -/
theorem resolventMoment_succ_eq_zero_of_lt (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mult : (perturbPoly A u v).rootMultiplicity ζ = k)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0) :
    ∀ m < k, resolventMoment A u v ζ (m + 1) = 0 := by
  have hζ : ζ ∉ spectrum ℂ A := notMem_spectrum_of_eval_minpoly_ne_zero A hmin
  have hQ : AnalyticAt ℂ (resolventForm A u v) ζ := analyticAt_resolventForm A u v hζ
  have hord := analyticOrderAt_resolventForm_eq A u v hk_pos hk_mult hmin
  have hderiv := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := k) hQ).mp hord
  intro m hm
  have hdm := hderiv.1 m hm
  rw [iteratedDeriv_resolventForm_eq A u v hζ m] at hdm
  have hfac : (-1 : ℂ) ^ m * (m.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact (mul_eq_zero.mp hdm).resolve_left hfac

/-- If `ζ` is a root of `perturbPoly A u v` of multiplicity `k ≥ 1` and `(minpoly ℂ A).eval ζ ≠ 0`,
then `resolventMoment A u v ζ (k + 1) ≠ 0`. -/
theorem resolventMoment_succ_ne_zero (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mult : (perturbPoly A u v).rootMultiplicity ζ = k)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0) :
    resolventMoment A u v ζ (k + 1) ≠ 0 := by
  have hζ : ζ ∉ spectrum ℂ A := notMem_spectrum_of_eval_minpoly_ne_zero A hmin
  have hQ : AnalyticAt ℂ (resolventForm A u v) ζ := analyticAt_resolventForm A u v hζ
  have hord := analyticOrderAt_resolventForm_eq A u v hk_pos hk_mult hmin
  have hdk := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := k) hQ).mp hord).2
  rw [iteratedDeriv_resolventForm_eq A u v hζ k] at hdk
  exact right_ne_zero_of_mul hdk

private lemma taylorSeries_neg {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    TauCeti.taylorSeries (-f) a = -TauCeti.taylorSeries f a := by
  have h : -f = (fun _ : ℂ ↦ (-1 : ℂ)) * f := by
    ext z
    simp
  rw [h, TauCeti.taylorSeries_mul analyticAt_const hf, TauCeti.taylorSeries_const,
    map_neg, map_one, neg_one_mul]

private lemma taylorSeries_sub {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hg : AnalyticAt ℂ g a) :
    TauCeti.taylorSeries (f - g) a = TauCeti.taylorSeries f a - TauCeti.taylorSeries g a := by
  rw [sub_eq_add_neg, TauCeti.taylorSeries_add hf hg.neg, taylorSeries_neg hg, ← sub_eq_add_neg]

private lemma taylorSeries_id_zero :
    TauCeti.taylorSeries (fun z : ℂ ↦ z) 0 = PowerSeries.X := by
  have h : (fun z : ℂ ↦ z) = fun z : ℂ ↦ z - 0 := funext fun z ↦ (sub_zero z).symm
  rw [h, TauCeti.taylorSeries_sub_const]

private lemma coeff_zero_pow (F : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff 0 (F ^ m) = PowerSeries.coeff 0 F ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih,
      pow_succ]

private lemma coeff_one_pow (F : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff 1 (F ^ m) =
      (m : ℂ) * PowerSeries.coeff 0 F ^ (m - 1) * PowerSeries.coeff 1 F := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [pow_succ, PowerSeries.coeff_mul, h1, Finset.sum_pair (by decide), coeff_zero_pow, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

private lemma coeff_X_pow_mul_zero (F : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X ^ m * F) = PowerSeries.coeff 0 F := by
  have h := PowerSeries.coeff_X_pow_mul F m 0
  rwa [zero_add] at h

private lemma coeff_X_pow_mul_lt (F : PowerSeries ℂ) {m j : ℕ} (hj : j < m) :
    PowerSeries.coeff j (PowerSeries.X ^ m * F) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff]
  intro hle
  omega

/-- Existence of a local analytic Puiseux branch `Λ` centered at `0` (`Λ 0 = ζ`) inverting
`resolventForm A u v (Λ w) = w ^ k` with two-term asymptotic expansion and local surjectivity onto a
neighborhood of `ζ`. -/
theorem exists_puiseux_branch_at_root (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mult : (perturbPoly A u v).rootMultiplicity ζ = k)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ Λ : ℂ → ℂ,
      AnalyticAt ℂ Λ 0 ∧
      Λ 0 = ζ ∧
      Set.InjOn Λ (Metric.ball 0 r) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r,
        Λ w ∉ spectrum ℂ A ∧
        resolventForm A u v (Λ w) = w ^ k ∧
        (w ≠ 0 → ∀ τ : ℂ, τ * w ^ k = 1 → Λ w ∈ spectrum ℂ (perturbMatrix A u v τ)) ∧
        ‖Λ w - (ζ - puiseuxRootCoeffOne A u v ζ k * w -
          puiseuxRootCoeffTwo A u v ζ k * w ^ 2)‖ ≤ C * ‖w‖ ^ 3) ∧
      ∃ δ > (0 : ℝ), Metric.ball ζ δ ⊆ Λ '' Metric.ball 0 r := by
  have hk_ne_nat : k ≠ 0 := by omega
  set Q : ℂ → ℂ := resolventForm A u v
  set a₁ : ℂ := resolventMoment A u v ζ (k + 1)
  set a₂ : ℂ := resolventMoment A u v ζ (k + 2)
  set b₁ : ℂ := puiseuxRootCoeffOne A u v ζ k
  set b₂ : ℂ := puiseuxRootCoeffTwo A u v ζ k
  have hζ : ζ ∉ spectrum ℂ A := notMem_spectrum_of_eval_minpoly_ne_zero A hmin
  have hQ_an : AnalyticAt ℂ Q ζ := analyticAt_resolventForm A u v hζ
  have ha₁_ne : a₁ ≠ 0 := resolventMoment_succ_ne_zero A u v hk_pos hk_mult hmin
  have ha_lt : ∀ m < k, resolventMoment A u v ζ (m + 1) = 0 :=
    resolventMoment_succ_eq_zero_of_lt A u v hk_pos hk_mult hmin
  have hQ_zero : Q ζ = 0 := by
    dsimp only [Q]
    rw [← resolventMoment_one]
    exact ha_lt 0 hk_pos
  have hQ_ord : analyticOrderAt (fun z ↦ Q z - Q ζ) ζ = (k : ℕ∞) := by
    simp only [hQ_zero, sub_zero]
    exact analyticOrderAt_resolventForm_eq A u v hk_pos hk_mult hmin
  obtain ⟨e, hζ_src, heζ, hsrc_sub, he_an, hesymm_an, hpow_eq⟩ :=
    hQ_an.exists_openPartialHomeomorph_sub_eq_pow hk_pos hQ_ord
      ((isOpen_compl_spectrum A).mem_nhds hζ)
  -- Identify the `m`-th Taylor coefficient of `Q` at `ζ`.
  obtain ⟨rQ, _, hQ_ball⟩ := hasFPowerSeriesOnBall_resolventForm A u v hζ
  have hQ_coeff : ∀ m : ℕ,
      PowerSeries.coeff m (TauCeti.taylorSeries Q ζ) =
        (-1 : ℂ) ^ m * resolventMoment A u v ζ (m + 1) := by
    intro m
    rw [hQ_ball.hasFPowerSeriesAt.coeff_taylorSeries]
    change (FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ (-1 : ℂ) ^ m * resolventMoment A u v ζ (m + 1)) m) (fun _ ↦ 1) = _
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
  -- Compute `(- deriv e ζ) ^ k = a₁` from `Q z = e z ^ k = (z - ζ) ^ k * (dslope e ζ z) ^ k`.
  have he_diff : DifferentiableAt ℂ e ζ := (he_an ζ hζ_src).differentiableAt
  have he_dslope_an : AnalyticAt ℂ (dslope e ζ) ζ := (he_an ζ hζ_src).dslope ζ
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - ζ) ζ := analyticAt_id.sub analyticAt_const
  have he_ev : Q =ᶠ[nhds ζ] fun z ↦ (z - ζ) ^ k * (dslope e ζ z) ^ k := by
    filter_upwards [e.open_source.mem_nhds hζ_src] with z hz
    have h1 : Q z = e z ^ k := by simpa [hQ_zero] using hpow_eq z hz
    have h2 : e z = (z - ζ) * dslope e ζ z := by
      have hds := sub_smul_dslope e ζ z
      rw [heζ, sub_zero, smul_eq_mul] at hds
      exact hds.symm
    rw [h1, h2, mul_pow]
  have hQ_ts : TauCeti.taylorSeries Q ζ =
      PowerSeries.X ^ k * (TauCeti.taylorSeries (dslope e ζ) ζ) ^ k := by
    rw [TauCeti.taylorSeries_congr he_ev]
    change TauCeti.taylorSeries (((fun z : ℂ ↦ z - ζ) ^ k) * (dslope e ζ ^ k)) ζ = _
    rw [TauCeti.taylorSeries_mul (hlin_an.pow k) (he_dslope_an.pow k),
      TauCeti.taylorSeries_pow hlin_an k, TauCeti.taylorSeries_pow he_dslope_an k,
      TauCeti.taylorSeries_sub_const]
  have hderiv_pow : (-deriv e ζ) ^ k = a₁ := by
    have hck := congrArg (PowerSeries.coeff k) hQ_ts
    rw [hQ_coeff k, coeff_X_pow_mul_zero, coeff_zero_pow, TauCeti.coeff_taylorSeries,
      Function.iterate_zero_apply, dslope_same] at hck
    calc (-deriv e ζ) ^ k
        = (-1 : ℂ) ^ k * (deriv e ζ) ^ k := by rw [← mul_pow, neg_one_mul]
      _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * a₁) := by rw [hck]
      _ = ((-1 : ℂ) * (-1 : ℂ)) ^ k * a₁ := by rw [← mul_assoc, ← mul_pow]
      _ = a₁ := by simp
  have hderiv_ne : deriv e ζ ≠ 0 := by
    intro h0
    rw [h0, neg_zero, zero_pow hk_ne_nat] at hderiv_pow
    exact ha₁_ne hderiv_pow.symm
  -- Define `η` and the uniformizing branch `Λ w = e.symm (η * w)`.
  have hb₁_pow : b₁ ^ k = a₁⁻¹ := puiseuxRootCoeffOne_pow A u v ζ k hk_pos ha₁_ne
  have hb₁_ne : b₁ ≠ 0 := puiseuxRootCoeffOne_ne_zero A u v ζ k ha₁_ne
  set η : ℂ := -deriv e ζ * b₁
  have hη_pow : η ^ k = 1 := by
    rw [mul_pow, hderiv_pow, hb₁_pow, mul_inv_cancel₀ ha₁_ne]
  have hη_ne : η ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk_ne_nat] at hη_pow
    exact zero_ne_one hη_pow
  let Λ : ℂ → ℂ := fun w ↦ e.symm (η * w)
  have h0_tgt : (0 : ℂ) ∈ e.target := heζ ▸ e.map_source hζ_src
  have hesymm_an0 : AnalyticAt ℂ e.symm 0 := hesymm_an 0 h0_tgt
  have hmul_an : AnalyticAt ℂ (fun w : ℂ ↦ η * w) 0 := analyticAt_const.mul analyticAt_id
  have hΛ_an : AnalyticAt ℂ Λ 0 := hesymm_an0.comp_of_eq hmul_an (mul_zero η)
  have hΛ0 : Λ 0 = ζ := by
    dsimp only [Λ]
    rw [mul_zero, ← heζ, e.left_inv hζ_src]
  -- Expand `Q z - a₁ * (ζ - z) ^ k - a₂ * (ζ - z) ^ (k + 1) = (z - ζ) ^ (k + 2) * Q_rem z`.
  let H : ℂ → ℂ := fun z ↦ Q z - a₁ * (ζ - z) ^ k - a₂ * (ζ - z) ^ (k + 1)
  have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ ζ - z) ζ := analyticAt_const.sub analyticAt_id
  have hH_an : AnalyticAt ℂ H ζ :=
    (hQ_an.sub (analyticAt_const.mul (hsub_an.pow k))).sub
      (analyticAt_const.mul (hsub_an.pow (k + 1)))
  have hts_sub_pow : ∀ m : ℕ,
      TauCeti.taylorSeries (fun z : ℂ ↦ (ζ - z) ^ m) ζ =
        PowerSeries.C ((-1 : ℂ) ^ m) * PowerSeries.X ^ m := by
    intro m
    have hfun : (fun z : ℂ ↦ (ζ - z) ^ m) = (-(fun z : ℂ ↦ z - ζ)) ^ m := by
      ext z
      simp [neg_sub]
    rw [hfun, TauCeti.taylorSeries_pow hlin_an.neg m, taylorSeries_neg hlin_an,
      TauCeti.taylorSeries_sub_const]
    have hnegX : -PowerSeries.X = PowerSeries.C (-1 : ℂ) * PowerSeries.X := by
      rw [map_neg, map_one, neg_one_mul]
    rw [hnegX, mul_pow, ← map_pow]
  have hH_ts : TauCeti.taylorSeries H ζ =
      TauCeti.taylorSeries Q ζ -
        PowerSeries.C a₁ * (PowerSeries.C ((-1 : ℂ) ^ k) * PowerSeries.X ^ k) -
        PowerSeries.C a₂ * (PowerSeries.C ((-1 : ℂ) ^ (k + 1)) * PowerSeries.X ^ (k + 1)) := by
    have hsubk : AnalyticAt ℂ (fun z : ℂ ↦ (ζ - z) ^ k) ζ := hsub_an.pow k
    have hsubk1 : AnalyticAt ℂ (fun z : ℂ ↦ (ζ - z) ^ (k + 1)) ζ := hsub_an.pow (k + 1)
    have hterm1_an : AnalyticAt ℂ (fun z ↦ a₁ * (ζ - z) ^ k) ζ := analyticAt_const.mul hsubk
    have hterm2_an : AnalyticAt ℂ (fun z ↦ a₂ * (ζ - z) ^ (k + 1)) ζ := analyticAt_const.mul hsubk1
    have hH1 : AnalyticAt ℂ (fun z ↦ Q z - a₁ * (ζ - z) ^ k) ζ := hQ_an.sub hterm1_an
    change TauCeti.taylorSeries
      ((fun z ↦ Q z - a₁ * (ζ - z) ^ k) - fun z ↦ a₂ * (ζ - z) ^ (k + 1)) ζ = _
    rw [taylorSeries_sub hH1 hterm2_an]
    change TauCeti.taylorSeries (Q - fun z ↦ a₁ * (ζ - z) ^ k) ζ -
      TauCeti.taylorSeries ((fun _ ↦ a₂) * fun z ↦ (ζ - z) ^ (k + 1)) ζ = _
    rw [taylorSeries_sub hQ_an hterm1_an]
    change TauCeti.taylorSeries Q ζ -
      TauCeti.taylorSeries ((fun _ ↦ a₁) * fun z ↦ (ζ - z) ^ k) ζ -
      TauCeti.taylorSeries ((fun _ ↦ a₂) * fun z ↦ (ζ - z) ^ (k + 1)) ζ = _
    rw [TauCeti.taylorSeries_mul analyticAt_const hsubk,
      TauCeti.taylorSeries_mul analyticAt_const hsubk1,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, hts_sub_pow k, hts_sub_pow (k + 1)]
  have hH_van : ∀ j < k + 2, (Function.swap dslope ζ)^[j] H ζ = 0 := by
    intro j hj
    rw [← TauCeti.coeff_taylorSeries, hH_ts, map_sub, map_sub, hQ_coeff j,
      ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow,
      ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have h1 : j ≠ k := hjk.ne
      have h2 : j ≠ k + 1 := by omega
      simp [ha_lt j hjk, h1, h2]
    · simp
      ring
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      simp
      ring
  let Q_rem : ℂ → ℂ := (Function.swap dslope ζ)^[k + 2] H
  have hQ_rem_an : AnalyticAt ℂ Q_rem ζ := hH_an.iterate_dslope (k + 2)
  have hQ_expand : ∀ z : ℂ,
      Q z = a₁ * (ζ - z) ^ k + a₂ * (ζ - z) ^ (k + 1) + (z - ζ) ^ (k + 2) * Q_rem z := by
    intro z
    have hds := pow_sub_smul_iterate_dslope_of_zero (k + 2) hH_van z
    rw [smul_eq_mul] at hds
    change (z - ζ) ^ (k + 2) * Q_rem z = Q z - a₁ * (ζ - z) ^ k - a₂ * (ζ - z) ^ (k + 1) at hds
    linear_combination -hds
  -- Choose `r₀ > 0` so `η * w ∈ e.target` for `w ∈ Metric.ball 0 r₀`.
  have hpre_open : IsOpen ((fun w : ℂ ↦ η * w) ⁻¹' e.target) :=
    e.open_target.preimage (continuous_const.mul continuous_id)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 (by simpa using h0_tgt)
  have hΛ_ball₀ : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
      Λ w ∉ spectrum ℂ A ∧ resolventForm A u v (Λ w) = w ^ k := by
    intro w hw
    have hηw : η * w ∈ e.target := hr₀_sub hw
    have hΛ_src : Λ w ∈ e.source := e.map_target hηw
    refine ⟨hsrc_sub hΛ_src, ?_⟩
    have hq := hpow_eq (Λ w) hΛ_src
    rw [hQ_zero, sub_zero, e.right_inv hηw, mul_pow, hη_pow, one_mul] at hq
    exact hq
  -- Compute `deriv Λ 0 = -b₁`.
  have hderiv_symm : deriv e.symm 0 = (deriv e ζ)⁻¹ := by
    have hesymm_hd : HasDerivAt e.symm (deriv e.symm 0) (e ζ) :=
      heζ ▸ hesymm_an0.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (e.symm ∘ e) (deriv e.symm 0 * deriv e ζ) ζ :=
      hesymm_hd.comp ζ he_diff.hasDerivAt
    have hid : id =ᶠ[nhds ζ] (e.symm ∘ e) :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hζ_src) fun z hz ↦ (e.left_inv hz).symm
    exact eq_inv_of_mul_eq_one_left ((hcomp.congr_of_eventuallyEq hid).deriv.symm.trans
      (hasDerivAt_id ζ).deriv)
  have hderiv_Λ : deriv Λ 0 = -b₁ := by
    have hesymm_hd0 : HasDerivAt e.symm (deriv e.symm 0) (η * 0) :=
      (mul_zero η).symm ▸ hesymm_an0.differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ ↦ η * w) η 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul η
    have hcomp : HasDerivAt Λ (deriv e.symm 0 * η) 0 := hesymm_hd0.comp 0 hmul
    rw [hcomp.deriv, hderiv_symm]
    change (deriv e ζ)⁻¹ * (-deriv e ζ * b₁) = -b₁
    field_simp
  -- Compute `PowerSeries.coeff 2 (TauCeti.taylorSeries Λ 0) = -b₂`.
  let ψ : ℂ → ℂ := fun w ↦ -dslope Λ 0 w
  have hψ_an : AnalyticAt ℂ ψ 0 := (hΛ_an.dslope 0).neg
  have hψ0 : ψ 0 = b₁ := by
    simp [ψ, dslope_same, hderiv_Λ]
  have hζ_sub_Λ : ∀ w : ℂ, ζ - Λ w = w * ψ w := by
    intro w
    have hds := sub_smul_dslope Λ 0 w
    rw [sub_zero, smul_eq_mul, hΛ0] at hds
    calc ζ - Λ w = -(Λ w - ζ) := (neg_sub _ _).symm
      _ = -(w * dslope Λ 0 w) := by rw [hds]
      _ = w * ψ w := by simp [ψ, mul_neg]
  let S : ℂ → ℂ := fun w ↦ (-1 : ℂ) ^ (k + 2) * ψ w ^ (k + 2) * Q_rem (Λ w)
  have hS_an : AnalyticAt ℂ S 0 :=
    (analyticAt_const.mul (hψ_an.pow (k + 2))).mul
      (hQ_rem_an.comp_of_eq hΛ_an hΛ0)
  let R₁ : ℂ → ℂ := fun w ↦ a₁ * ψ w ^ k + w * a₂ * ψ w ^ (k + 1) + w ^ 2 * S w
  have hR₁_an : AnalyticAt ℂ R₁ 0 :=
    ((analyticAt_const.mul (hψ_an.pow k)).add
      ((analyticAt_id.mul analyticAt_const).mul (hψ_an.pow (k + 1)))).add
      ((analyticAt_id.pow 2).mul hS_an)
  have hR₁_eq : R₁ =ᶠ[nhds 0] fun _ ↦ (1 : ℂ) := by
    have hR₁_ne : ∀ w ∈ Metric.ball (0 : ℂ) r₀, w ≠ 0 → R₁ w = 1 := by
      intro w hw hw0
      have hwk : w ^ k ≠ 0 := pow_ne_zero k hw0
      have hQΛ : Q (Λ w) = w ^ k := (hΛ_ball₀ w hw).2
      have hsub := hζ_sub_Λ w
      have hm1 : (-1 : ℂ) ^ (k + 2) = (-1 : ℂ) ^ k := by
        rw [pow_add]
        norm_num
      have hmul : w ^ k * R₁ w = w ^ k * 1 := by
        calc w ^ k * R₁ w
            = a₁ * (ζ - Λ w) ^ k + a₂ * (ζ - Λ w) ^ (k + 1) +
                (Λ w - ζ) ^ (k + 2) * Q_rem (Λ w) := by
              have hΛ_sub : Λ w - ζ = -(w * ψ w) := by rw [← hsub, neg_sub]
              rw [hsub, hΛ_sub]
              simp only [R₁, S, hm1]
              ring_nf
          _ = Q (Λ w) := (hQ_expand (Λ w)).symm
          _ = w ^ k * 1 := by rw [hQΛ, mul_one]
      exact mul_left_cancel₀ hwk hmul
    have hR₁0 : R₁ 0 = 1 := by
      by_contra hne
      have hε : 0 < ‖R₁ 0 - 1‖ / 2 := half_pos (norm_sub_pos_iff.mpr hne)
      obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp hR₁_an.continuousAt _ hε
      set w : ℂ := ((min r₀ δ / 2 : ℝ) : ℂ)
      have hw_pos : 0 < min r₀ δ / 2 := half_pos (lt_min hr₀ hδ)
      have hw_norm : ‖w‖ = min r₀ δ / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
      have hw_ball : w ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, hw_norm]
        linarith [min_le_left r₀ δ]
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hw_pos)
      have hw_lt_δ : dist w 0 < δ := by
        rw [dist_zero_right, hw_norm]
        linarith [min_le_right r₀ δ]
      have h1 := hR₁_ne w hw_ball hw_ne
      have h2 := hδ_bd hw_lt_δ
      rw [h1, dist_eq_norm, norm_sub_rev] at h2
      linarith
    filter_upwards [Metric.ball_mem_nhds 0 hr₀] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hR₁0
    · exact hR₁_ne w hw hw0
  have hR₁_ts : TauCeti.taylorSeries R₁ 0 = 1 := by
    rw [TauCeti.taylorSeries_congr hR₁_eq, TauCeti.taylorSeries_const, map_one]
  set Ψ := TauCeti.taylorSeries ψ 0
  have hR₁_expand : TauCeti.taylorSeries R₁ 0 =
      PowerSeries.C a₁ * Ψ ^ k + PowerSeries.X * PowerSeries.C a₂ * Ψ ^ (k + 1) +
        PowerSeries.X ^ 2 * TauCeti.taylorSeries S 0 := by
    have hid_an : AnalyticAt ℂ (fun w : ℂ ↦ w) 0 := analyticAt_id
    have hψk : AnalyticAt ℂ (fun w ↦ ψ w ^ k) 0 := hψ_an.pow k
    have hψk1 : AnalyticAt ℂ (fun w ↦ ψ w ^ (k + 1)) 0 := hψ_an.pow (k + 1)
    have hT1 : AnalyticAt ℂ (fun w ↦ a₁ * ψ w ^ k) 0 := analyticAt_const.mul hψk
    have hT2 : AnalyticAt ℂ (fun w ↦ w * a₂ * ψ w ^ (k + 1)) 0 :=
      (analyticAt_id.mul analyticAt_const).mul hψk1
    have hT12 : AnalyticAt ℂ (fun w ↦ a₁ * ψ w ^ k + w * a₂ * ψ w ^ (k + 1)) 0 := hT1.add hT2
    have hT3 : AnalyticAt ℂ (fun w ↦ w ^ 2 * S w) 0 := (analyticAt_id.pow 2).mul hS_an
    change TauCeti.taylorSeries
      ((fun w ↦ a₁ * ψ w ^ k + w * a₂ * ψ w ^ (k + 1)) + fun w ↦ w ^ 2 * S w) 0 = _
    rw [TauCeti.taylorSeries_add hT12 hT3]
    change TauCeti.taylorSeries
      ((fun w ↦ a₁ * ψ w ^ k) + fun w ↦ w * a₂ * ψ w ^ (k + 1)) 0 +
      TauCeti.taylorSeries ((fun w : ℂ ↦ w) ^ 2 * S) 0 = _
    rw [TauCeti.taylorSeries_add hT1 hT2,
      TauCeti.taylorSeries_mul (hid_an.pow 2) hS_an,
      TauCeti.taylorSeries_pow hid_an 2, taylorSeries_id_zero]
    have hT1_ts : TauCeti.taylorSeries (fun w ↦ a₁ * ψ w ^ k) 0 = PowerSeries.C a₁ * Ψ ^ k := by
      change TauCeti.taylorSeries ((fun _ ↦ a₁) * fun w ↦ ψ w ^ k) 0 = _
      rw [TauCeti.taylorSeries_mul analyticAt_const hψk, TauCeti.taylorSeries_const]
      change PowerSeries.C a₁ * TauCeti.taylorSeries (ψ ^ k) 0 = _
      rw [TauCeti.taylorSeries_pow hψ_an k]
    have hT2_ts : TauCeti.taylorSeries (fun w ↦ w * a₂ * ψ w ^ (k + 1)) 0 =
        PowerSeries.X * PowerSeries.C a₂ * Ψ ^ (k + 1) := by
      change TauCeti.taylorSeries
        (((fun w : ℂ ↦ w) * fun _ ↦ a₂) * fun w ↦ ψ w ^ (k + 1)) 0 = _
      rw [TauCeti.taylorSeries_mul (hid_an.mul analyticAt_const) hψk1,
        TauCeti.taylorSeries_mul hid_an analyticAt_const,
        taylorSeries_id_zero, TauCeti.taylorSeries_const]
      change PowerSeries.X * PowerSeries.C a₂ * TauCeti.taylorSeries (ψ ^ (k + 1)) 0 = _
      rw [TauCeti.taylorSeries_pow hψ_an (k + 1)]
    rw [hT1_ts, hT2_ts]
  have hΨ0 : PowerSeries.coeff 0 Ψ = b₁ := by
    rw [TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, hψ0]
  have hΨ1 : PowerSeries.coeff 1 Ψ = -PowerSeries.coeff 2 (TauCeti.taylorSeries Λ 0) := by
    rw [TauCeti.coeff_taylorSeries, TauCeti.coeff_taylorSeries, Function.iterate_one,
      Function.iterate_succ_apply']
    have hd_neg : dslope (fun w ↦ -dslope Λ 0 w) 0 0 = -dslope (dslope Λ 0) 0 0 := by
      rw [dslope_same, dslope_same]
      exact ((hΛ_an.dslope 0).differentiableAt.hasDerivAt.neg).deriv
    exact hd_neg
  have hc2_eq : PowerSeries.coeff 2 (TauCeti.taylorSeries Λ 0) = -b₂ := by
    set c₂ : ℂ := PowerSeries.coeff 2 (TauCeti.taylorSeries Λ 0)
    have hc1 := congrArg (PowerSeries.coeff 1) (hR₁_ts.symm.trans hR₁_expand)
    rw [PowerSeries.coeff_one, map_add, map_add,
      coeff_X_pow_mul_lt _ (by omega : 1 < 2), add_zero] at hc1
    simp only [Nat.one_ne_zero, ↓reduceIte] at hc1
    have hterm1 : PowerSeries.coeff 1 (PowerSeries.C a₁ * Ψ ^ k) =
        a₁ * ((k : ℂ) * b₁ ^ (k - 1) * (-c₂)) := by
      rw [PowerSeries.coeff_C_mul, coeff_one_pow, hΨ0, hΨ1]
    have hterm2 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C a₂ * Ψ ^ (k + 1)) =
        a₂ * b₁ ^ (k + 1) := by
      rw [mul_assoc, ← pow_one PowerSeries.X, coeff_X_pow_mul_zero,
        PowerSeries.coeff_C_mul, coeff_zero_pow, hΨ0]
    rw [hterm1, hterm2] at hc1
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne_nat
    have hbk_ne : b₁ ^ (k - 1) ≠ 0 := pow_ne_zero _ hb₁_ne
    have hdenom : (k : ℂ) * a₁ * b₁ ^ (k - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hk_ne ha₁_ne) hbk_ne
    have hpow_split : b₁ ^ (k + 1) = b₁ ^ (k - 1) * b₁ ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_split] at hc1
    have hlin : c₂ * ((k : ℂ) * a₁ * b₁ ^ (k - 1)) = a₂ * (b₁ ^ (k - 1) * b₁ ^ 2) := by
      linear_combination hc1
    have hdiv : c₂ = (a₂ * (b₁ ^ (k - 1) * b₁ ^ 2)) / ((k : ℂ) * a₁ * b₁ ^ (k - 1)) :=
      eq_div_of_mul_eq hdenom hlin
    rw [hdiv]
    change _ = -(-(1 / (k : ℂ)) * (b₁ ^ 2 * a₂ / a₁))
    field_simp
  -- Extract degree-3 remainder `E w = w ^ 3 * R w` and bound `‖R w‖ ≤ C`.
  let E : ℂ → ℂ := fun w ↦ Λ w - (ζ - b₁ * w - b₂ * w ^ 2)
  have hE_an : AnalyticAt ℂ E 0 :=
    hΛ_an.sub ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).sub
      (analyticAt_const.mul (analyticAt_id.pow 2)))
  have hE_van : ∀ j < 3, (Function.swap dslope 0)^[j] E 0 = 0 := by
    intro j hj
    rw [← TauCeti.coeff_taylorSeries]
    have hid_an : AnalyticAt ℂ (fun w : ℂ ↦ w) 0 := analyticAt_id
    have hP1 : AnalyticAt ℂ (fun w : ℂ ↦ ζ - b₁ * w) 0 :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hP2 : AnalyticAt ℂ (fun w : ℂ ↦ b₂ * w ^ 2) 0 :=
      analyticAt_const.mul (analyticAt_id.pow 2)
    have hP_an : AnalyticAt ℂ (fun w : ℂ ↦ ζ - b₁ * w - b₂ * w ^ 2) 0 := hP1.sub hP2
    have hP1_ts : TauCeti.taylorSeries (fun w : ℂ ↦ ζ - b₁ * w) 0 =
        PowerSeries.C ζ - PowerSeries.C b₁ * PowerSeries.X := by
      change TauCeti.taylorSeries ((fun _ ↦ ζ) - (fun _ ↦ b₁) * fun w : ℂ ↦ w) 0 = _
      rw [taylorSeries_sub analyticAt_const (analyticAt_const.mul hid_an),
        TauCeti.taylorSeries_mul analyticAt_const hid_an,
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, taylorSeries_id_zero]
    have hP2_ts : TauCeti.taylorSeries (fun w : ℂ ↦ b₂ * w ^ 2) 0 =
        PowerSeries.C b₂ * PowerSeries.X ^ 2 := by
      change TauCeti.taylorSeries ((fun _ ↦ b₂) * (fun w : ℂ ↦ w) ^ 2) 0 = _
      rw [TauCeti.taylorSeries_mul analyticAt_const (hid_an.pow 2),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hid_an 2,
        taylorSeries_id_zero]
    have hP_ts : TauCeti.taylorSeries (fun w : ℂ ↦ ζ - b₁ * w - b₂ * w ^ 2) 0 =
        PowerSeries.C ζ - PowerSeries.C b₁ * PowerSeries.X -
          PowerSeries.C b₂ * PowerSeries.X ^ 2 := by
      change TauCeti.taylorSeries
        ((fun w : ℂ ↦ ζ - b₁ * w) - fun w : ℂ ↦ b₂ * w ^ 2) 0 = _
      rw [taylorSeries_sub hP1 hP2, hP1_ts, hP2_ts]
    change PowerSeries.coeff j (TauCeti.taylorSeries (Λ - fun w ↦ ζ - b₁ * w - b₂ * w ^ 2) 0) = 0
    rw [taylorSeries_sub hΛ_an hP_an, hP_ts, map_sub, map_sub, map_sub]
    have hΛ0_coeff : PowerSeries.coeff 0 (TauCeti.taylorSeries Λ 0) = ζ := by
      rw [TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, hΛ0]
    have hΛ1_coeff : PowerSeries.coeff 1 (TauCeti.taylorSeries Λ 0) = -b₁ := by
      rw [TauCeti.coeff_taylorSeries, Function.iterate_one]
      change dslope Λ 0 0 = -b₁
      rw [dslope_same, hderiv_Λ]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hΛ0_coeff]
      simp
    · rw [hΛ1_coeff]
      simp
    · rw [hc2_eq]
      simp
  let R : ℂ → ℂ := (Function.swap dslope 0)^[3] E
  have hR_an : AnalyticAt ℂ R 0 := hE_an.iterate_dslope 3
  obtain ⟨r₁, hr₁, hR_bd⟩ := Metric.continuousAt_iff.mp hR_an.continuousAt 1 zero_lt_one
  set r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀ hr₁
  set C : ℝ := ‖R 0‖ + 1
  have hC_nonneg : 0 ≤ C := by positivity
  -- Establish local surjectivity `Metric.ball ζ δ ⊆ Λ '' Metric.ball 0 r`.
  have he_cont : ContinuousAt e ζ := (he_an ζ hζ_src).continuousAt
  obtain ⟨δ₀, hδ₀, hδ₀_src⟩ := Metric.isOpen_iff.mp e.open_source ζ hζ_src
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ :=
    Metric.continuousAt_iff.mp he_cont (‖η‖ * r) (mul_pos (norm_pos_iff.mpr hη_ne) hr_pos)
  set δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀ hδ₁
  refine ⟨r, hr_pos, C, hC_nonneg, Λ, hΛ_an, hΛ0, ?_, ?_, δ, hδ_pos, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hw₁' : η * w₁ ∈ e.target :=
      hr₀_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hw₁ (min_le_left _ _)))
    have hw₂' : η * w₂ ∈ e.target :=
      hr₀_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hw₂ (min_le_left _ _)))
    exact mul_left_cancel₀ hη_ne (e.symm.injOn hw₁' hw₂' hEq)
  · intro w hw
    have hw₀ : w ∈ Metric.ball (0 : ℂ) r₀ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
    have hw₁ : w ∈ Metric.ball (0 : ℂ) r₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
    obtain ⟨hnot_spec, hQ_eq⟩ := hΛ_ball₀ w hw₀
    refine ⟨hnot_spec, hQ_eq, fun _ τ hτ ↦ ?_, ?_⟩
    · rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, eval_charpoly_eq_det,
        det_sub_perturbMatrix_eq A u v τ hnot_spec, hQ_eq, hτ, sub_self, mul_zero]
    · have hE_eq : E w = w ^ 3 * R w := by
        have hds := (pow_sub_smul_iterate_dslope_of_zero 3 hE_van w).symm
        rwa [sub_zero, smul_eq_mul] at hds
      have hRw : ‖R w‖ ≤ C := by
        have hdist : ‖R w - R 0‖ < 1 := by
          simpa [dist_eq_norm] using hR_bd hw₁
        calc ‖R w‖ = ‖(R w - R 0) + R 0‖ := by ring_nf
          _ ≤ ‖R w - R 0‖ + ‖R 0‖ := norm_add_le _ _
          _ ≤ 1 + ‖R 0‖ := by linarith
          _ = C := add_comm 1 ‖R 0‖
      calc ‖Λ w - (ζ - b₁ * w - b₂ * w ^ 2)‖
          = ‖E w‖ := rfl
        _ = ‖w ^ 3 * R w‖ := by rw [hE_eq]
        _ = ‖w‖ ^ 3 * ‖R w‖ := by rw [norm_mul, norm_pow]
        _ ≤ ‖w‖ ^ 3 * C := mul_le_mul_of_nonneg_left hRw (pow_nonneg (norm_nonneg w) 3)
        _ = C * ‖w‖ ^ 3 := mul_comm _ _
  · intro z hz
    have hz₀ : z ∈ e.source :=
      hδ₀_src (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)))
    have hz₁ : dist z ζ < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
    have hez_norm : ‖e z‖ < ‖η‖ * r := by
      simpa [heζ, dist_eq_norm] using hδ₁_ball hz₁
    refine ⟨η⁻¹ * e z, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv]
      calc ‖η‖⁻¹ * ‖e z‖
          < ‖η‖⁻¹ * (‖η‖ * r) :=
            mul_lt_mul_of_pos_left hez_norm (inv_pos.mpr (norm_pos_iff.mpr hη_ne))
        _ = r := inv_mul_cancel_left₀ (norm_pos_iff.mpr hη_ne).ne' r
    · simp only [Λ]
      rw [← mul_assoc, mul_inv_cancel₀ hη_ne, one_mul, e.left_inv hz₀]

end OrderAndBranch

section MainTheoremAndMonodromy

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_cpow_ofReal {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    ‖z ^ (x : ℂ)‖ = ‖z‖ ^ x := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma exp_two_pi_mul_I_div_inj {k : ℕ} (hk : 0 < k) {j₁ j₂ : Fin k}
    (h : Complex.exp (2 * π * I * (j₁ : ℂ) / (k : ℂ)) =
      Complex.exp (2 * π * I * (j₂ : ℂ) / (k : ℂ))) : j₁ = j₂ := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h2pi_ne : (2 : ℂ) * π * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hmul : (2 * π * I) * (((j₁ : ℂ) - (j₂ : ℂ)) / (k : ℂ) - (m : ℂ)) = 0 := by
    calc (2 * π * I) * (((j₁ : ℂ) - (j₂ : ℂ)) / (k : ℂ) - (m : ℂ))
        = 2 * π * I * (j₁ : ℂ) / (k : ℂ) -
            (2 * π * I * (j₂ : ℂ) / (k : ℂ) + (m : ℂ) * (2 * π * I)) := by ring
      _ = 0 := sub_eq_zero.mpr hm
  have hdiv : ((j₁ : ℂ) - (j₂ : ℂ)) / (k : ℂ) = (m : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2pi_ne)
  have hj_c : (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℂ) = ((m * (k : ℤ) : ℤ) : ℂ) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
    exact (div_eq_iff hk_ne).mp hdiv
  have hj_z : (j₁ : ℤ) - (j₂ : ℤ) = m * (k : ℤ) := Int.cast_inj.mp hj_c
  have hj1_lt : (j₁ : ℤ) < k := Int.ofNat_lt.mpr j₁.isLt
  have hj2_lt : (j₂ : ℤ) < k := Int.ofNat_lt.mpr j₂.isLt
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hle : m * (k : ℤ) ≤ -1 * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg k)
      omega
    · have hge : 1 * (k : ℤ) ≤ m * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg k)
      omega
  rw [hm0, zero_mul, sub_eq_zero] at hj_z
  exact Fin.ext (Int.ofNat.inj hj_z)

private lemma tau_mul_root_pow_eq_one {τ : ℂ} (hτ : τ ≠ 0) {k : ℕ} (hk : 0 < k) (j : Fin k) :
    let w := τ ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ))
    τ * w ^ k = 1 := by
  intro w
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1 : (τ ^ (-(1 : ℂ) / (k : ℂ))) ^ k = τ⁻¹ := by
    rw [cpow_nat_pow, div_mul_cancel₀ _ hk_ne, Complex.cpow_neg_one]
  have h2 : (Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ))) ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (k : ℂ) * (2 * π * I * (j : ℂ) / (k : ℂ)) = (j : ℕ) * (2 * π * I) := by
      field_simp
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  rw [mul_pow, h1, h2, mul_one, mul_inv_cancel₀ hτ]

/-- Puiseux expansion of the `k` eigenvalues of `perturbMatrix A u v τ` converging to a root `ζ` of
`perturbPoly A u v` of multiplicity `k ≥ 1` outside the roots of `minpoly ℂ A`. -/
theorem exists_eigenvalues_puiseux_at_root (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mult : (perturbPoly A u v).rootMultiplicity ζ = k)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0) :
    resolventMoment A u v ζ (k + 1) ≠ 0 ∧
      ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ b₁ : Fin k → ℂ, ∃ lam : Fin k → ℂ → ℂ,
        b₁ ⟨0, hk_pos⟩ = puiseuxRootCoeffOne A u v ζ k ∧
        (∀ j, b₁ j ^ k = (resolventMoment A u v ζ (k + 1))⁻¹) ∧
        Pairwise (fun j₁ j₂ ↦ b₁ j₁ ≠ b₁ j₂) ∧
        (∀ τ : ℂ, R < ‖τ‖ →
          (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
          Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ) ∧
          ‖lam ⟨0, hk_pos⟩ τ -
            (ζ - puiseuxRootCoeffOne A u v ζ k * τ ^ (-(1 : ℂ) / (k : ℂ)) -
              puiseuxRootCoeffTwo A u v ζ k * τ ^ (-(2 : ℂ) / (k : ℂ)))‖ ≤
            C * ‖τ‖ ^ (-(3 : ℝ) / (k : ℝ)) ∧
          (∀ j : Fin k, (let w := τ ^ (-(1 : ℂ) / (k : ℂ)) *
              Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ))
            τ * w ^ k = 1 ∧
            ‖lam j τ -
              (ζ - puiseuxRootCoeffOne A u v ζ k * w -
                puiseuxRootCoeffTwo A u v ζ k * w ^ 2)‖ ≤
              C * ‖τ‖ ^ (-(3 : ℝ) / (k : ℝ))))) := by
  have ha₁ : resolventMoment A u v ζ (k + 1) ≠ 0 :=
    resolventMoment_succ_ne_zero A u v hk_pos hk_mult hmin
  refine ⟨ha₁, ?_⟩
  obtain ⟨r, hr_pos, C, hC_nonneg, Λ, _, _, hΛ_inj, hΛ_ball, _⟩ :=
    exists_puiseux_branch_at_root A u v hk_pos hk_mult hmin
  set R : ℝ := r ^ (-(k : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr_pos _
  let b₁ : Fin k → ℂ :=
    fun j ↦ puiseuxRootCoeffOne A u v ζ k * Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ))
  let wfn : Fin k → ℂ → ℂ :=
    fun j τ ↦ τ ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ))
  let lam : Fin k → ℂ → ℂ := fun j τ ↦ Λ (wfn j τ)
  refine ⟨R, hR_pos, C, hC_nonneg, b₁, lam, ?_, ?_, ?_, ?_⟩
  · simp [b₁]
  · intro j
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_pow, puiseuxRootCoeffOne_pow A u v ζ k hk_pos ha₁, ← Complex.exp_nat_mul]
    have hexp : (k : ℂ) * (2 * π * I * (j : ℂ) / (k : ℂ)) = (j : ℕ) * (2 * π * I) := by
      field_simp
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · intro j₁ j₂ hij hEq
    exact hij (exp_two_pi_mul_I_div_inj hk_pos
      (mul_left_cancel₀ (puiseuxRootCoeffOne_ne_zero A u v ζ k ha₁) hEq))
  · intro τ hτ_gt
    have hτ_norm : 0 < ‖τ‖ := lt_trans hR_pos hτ_gt
    have hτ_ne : τ ≠ 0 := norm_pos_iff.mp hτ_norm
    have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hexp_neg : -(1 : ℝ) / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_r_pos
    have hw_norm : ∀ j : Fin k, ‖wfn j τ‖ = ‖τ‖ ^ (-(1 : ℝ) / (k : ℝ)) := by
      intro j
      simp only [wfn, norm_mul]
      have harg : 2 * π * I * (j : ℂ) / (k : ℂ) =
          (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) * I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [hexp_c, norm_cpow_ofReal hτ_ne]
    have hw_ball : ∀ j : Fin k, wfn j τ ∈ Metric.ball (0 : ℂ) r := by
      intro j
      rw [Metric.mem_ball, dist_zero_right, hw_norm j]
      calc ‖τ‖ ^ (-(1 : ℝ) / (k : ℝ))
          < R ^ (-(1 : ℝ) / (k : ℝ)) :=
            Real.rpow_lt_rpow_of_neg hR_pos hτ_gt hexp_neg
        _ = (r ^ (-(k : ℝ))) ^ (-(1 : ℝ) / (k : ℝ)) := rfl
        _ = r ^ ((-(k : ℝ)) * (-(1 : ℝ) / (k : ℝ))) :=
            (Real.rpow_mul hr_pos.le _ _).symm
        _ = r ^ (1 : ℝ) := by
            congr 1
            field_simp
        _ = r := Real.rpow_one r
    have hw_ne : ∀ j : Fin k, wfn j τ ≠ 0 := by
      intro j
      rw [← norm_pos_iff, hw_norm j]
      exact Real.rpow_pos_of_pos hτ_norm _
    have hw_pow3 : (‖τ‖ ^ (-(1 : ℝ) / (k : ℝ))) ^ 3 = ‖τ‖ ^ (-(3 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_norm.le]
      congr 1
      norm_num
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨hnotA, _, hspec, _⟩ := hΛ_ball (wfn j τ) (hw_ball j)
      exact ⟨hspec (hw_ne j) τ (tau_mul_root_pow_eq_one hτ_ne hk_pos j), hnotA⟩
    · intro j₁ j₂ hij hEq
      have hw_eq := hΛ_inj (hw_ball j₁) (hw_ball j₂) hEq
      have hcpow_ne : τ ^ (-(1 : ℂ) / (k : ℂ)) ≠ 0 := cpow_ne_zero_of_ne hτ_ne _
      exact hij (exp_two_pi_mul_I_div_inj hk_pos (mul_left_cancel₀ hcpow_ne hw_eq))
    · obtain ⟨_, _, _, hbd⟩ := hΛ_ball (wfn ⟨0, hk_pos⟩ τ) (hw_ball ⟨0, hk_pos⟩)
      have hw0 : wfn ⟨0, hk_pos⟩ τ = τ ^ (-(1 : ℂ) / (k : ℂ)) := by
        simp [wfn]
      have hw0_sq : wfn ⟨0, hk_pos⟩ τ ^ 2 = τ ^ (-(2 : ℂ) / (k : ℂ)) := by
        rw [hw0, cpow_nat_pow, Nat.cast_ofNat]
        congr 1
        ring
      rw [hw_norm ⟨0, hk_pos⟩, hw_pow3, hw0_sq] at hbd
      change ‖Λ (wfn ⟨0, hk_pos⟩ τ) - _‖ ≤ _
      rw [hw0]
      rw [hw0] at hbd
      exact hbd
    · intro j
      refine ⟨tau_mul_root_pow_eq_one hτ_ne hk_pos j, ?_⟩
      obtain ⟨_, _, _, hbd⟩ := hΛ_ball (wfn j τ) (hw_ball j)
      rw [hw_norm j, hw_pow3] at hbd
      exact hbd

private lemma exists_exp_I_mul_eq_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π), Complex.exp (I * (θ : ℂ)) = u := by
  by_cases harg : 0 ≤ u.arg
  · refine ⟨u.arg, ⟨harg, le_trans (Complex.arg_le_pi u) (by linarith [Real.pi_pos])⟩, ?_⟩
    simpa [mul_comm, hu] using Complex.norm_mul_exp_arg_mul_I u
  · push Not at harg
    have hlt := Complex.neg_pi_lt_arg u
    refine ⟨u.arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    have hexp : I * ((u.arg + 2 * π : ℝ) : ℂ) = (u.arg : ℂ) * I + 2 * π * I := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u

/-- Local closed-curve parametrization `γ t θ` of the `k` eigenvalues of
`perturbMatrix A u v (t * exp (I * φ))` converging to `ζ` as `t → ∞`, with uniform `O(t ^ (-3 / k))`
asymptotic error and surjectivity onto all perturbed eigenvalues in `Metric.ball ζ ε`. -/
theorem exists_root_curve_asymptotic (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mult : (perturbPoly A u v).rootMultiplicity ζ = k)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0)
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_sub : Metric.ball ζ ε₀ ⊆ {z | z ∉ spectrum ℂ A}) :
    ∃ ε ∈ Set.Ioo 0 ε₀, ∃ T₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ γ : ℝ → ℝ → ℂ,
      ∀ t > T₀,
        Continuous (γ t) ∧
        (∀ θ, γ t (θ + 2 * π) = γ t θ) ∧
        (∀ θ, γ t θ ∈ Metric.ball ζ ε) ∧
        (∀ θ ∈ Set.Icc 0 (2 * π),
          ∃ φ ∈ Set.Icc 0 (2 * π),
            γ t θ ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) \ spectrum ℂ A) ∧
        (∀ θ : ℝ,
          ‖γ t θ - (ζ - puiseuxRootCoeffOne A u v ζ k * (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) *
            Complex.exp (I * θ) -
            puiseuxRootCoeffTwo A u v ζ k * (t : ℂ) ^ (-(2 : ℂ) / (k : ℂ)) *
            Complex.exp (2 * I * θ))‖ ≤ C * t ^ (-(3 : ℝ) / (k : ℝ))) ∧
        (∀ φ : ℝ, ∀ z ∈ Metric.ball ζ ε,
          z ∈ spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * φ))) →
          ∃ θ ∈ Set.Icc 0 (2 * π), γ t θ = z) := by
  set Q : ℂ → ℂ := resolventForm A u v
  obtain ⟨r, hr_pos, C, hC_nonneg, Λ, hΛ_an, hΛ0, _, hΛ_ball, δ, hδ_pos, hsurj⟩ :=
    exists_puiseux_branch_at_root A u v hk_pos hk_mult hmin
  set ε : ℝ := min (ε₀ / 2) δ
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) hδ_pos
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hε_le_δ : ε ≤ δ := min_le_right _ _
  -- Find radius `r₁ ≤ r` where `Λ` is continuous and maps into `Metric.ball ζ ε`.
  obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := Metric.eventually_nhds_iff.mp hΛ_an.eventually_analyticAt
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.continuousAt_iff.mp hΛ_an.continuousAt ε hε_pos
  set r' : ℝ := min r (min r₁ r₂)
  have hr'_pos : 0 < r' := lt_min hr_pos (lt_min hr₁_pos hr₂_pos)
  set T₀ : ℝ := r' ^ (-(k : ℝ))
  have hT₀_pos : 0 < T₀ := Real.rpow_pos_of_pos hr'_pos _
  let wcurve : ℝ → ℝ → ℂ :=
    fun t θ ↦ (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (I * (θ : ℂ))
  let γ : ℝ → ℝ → ℂ := fun t θ ↦ Λ (wcurve t θ)
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, T₀, hT₀_pos, C, hC_nonneg, γ, fun t ht_gt ↦ ?_⟩
  have ht_pos : 0 < t := lt_trans hT₀_pos ht_gt
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hexp_neg : -(1 : ℝ) / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_r_pos
  have hw_norm : ∀ θ : ℝ, ‖wcurve t θ‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
    intro θ
    simp only [wcurve, norm_mul]
    have harg : I * (θ : ℂ) = (θ : ℂ) * I := mul_comm _ _
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp_c, norm_cpow_ofReal ht_ne, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hw_lt_r' : ∀ θ : ℝ, ‖wcurve t θ‖ < r' := by
    intro θ
    rw [hw_norm θ]
    calc t ^ (-(1 : ℝ) / (k : ℝ))
        < T₀ ^ (-(1 : ℝ) / (k : ℝ)) :=
          Real.rpow_lt_rpow_of_neg hT₀_pos ht_gt hexp_neg
      _ = (r' ^ (-(k : ℝ))) ^ (-(1 : ℝ) / (k : ℝ)) := rfl
      _ = r' ^ ((-(k : ℝ)) * (-(1 : ℝ) / (k : ℝ))) :=
          (Real.rpow_mul hr'_pos.le _ _).symm
      _ = r' ^ (1 : ℝ) := by
          congr 1
          field_simp
      _ = r' := Real.rpow_one r'
  have hw_ball_r : ∀ θ : ℝ, wcurve t θ ∈ Metric.ball (0 : ℂ) r := fun θ ↦
    Metric.mem_ball.mpr
      (by rw [dist_zero_right]; exact lt_of_lt_of_le (hw_lt_r' θ) (min_le_left _ _))
  have hw_ball_r₁ : ∀ θ : ℝ, wcurve t θ ∈ Metric.ball (0 : ℂ) r₁ := fun θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' θ) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hw_ball_r₂ : ∀ θ : ℝ, wcurve t θ ∈ Metric.ball (0 : ℂ) r₂ := fun θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' θ) (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Continuity of `γ t`
    have hw_cont : Continuous (wcurve t) := by
      change Continuous fun θ : ℝ ↦
        (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) * Complex.exp (I * (θ : ℂ))
      fun_prop
    rw [continuous_iff_continuousAt]
    intro θ
    exact (hr₁_an (Metric.mem_ball.mp (hw_ball_r₁ θ))).continuousAt.comp hw_cont.continuousAt
  · -- `2π`-periodicity of `γ t`
    intro θ
    have hper : wcurve t (θ + 2 * π) = wcurve t θ := by
      simp only [wcurve]
      have hexp : I * ((θ + 2 * π : ℝ) : ℂ) = I * (θ : ℂ) + 2 * π * I := by
        push_cast
        ring
      rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [γ, hper]
  · -- Containment in `Metric.ball ζ ε`
    intro θ
    have hdist := hr₂_ball (hw_ball_r₂ θ)
    simpa [γ, hΛ0] using hdist
  · -- Eigenvalue membership for `θ ∈ [0, 2π]`
    intro θ _
    have hk_2pi_pos : 0 < 2 * π := by positivity
    let m : ℤ := ⌊-((k : ℝ) * θ) / (2 * π)⌋
    let φ : ℝ := -((k : ℝ) * θ) - (m : ℝ) * (2 * π)
    have hm_le : (m : ℝ) ≤ -((k : ℝ) * θ) / (2 * π) := Int.floor_le _
    have hm_lt : -((k : ℝ) * θ) / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hφ_nonneg : 0 ≤ φ := by
      have h1 : (m : ℝ) * (2 * π) ≤ -((k : ℝ) * θ) := (le_div_iff₀ hk_2pi_pos).mp hm_le
      linarith
    have hφ_le : φ ≤ 2 * π := by
      have h2 : -((k : ℝ) * θ) < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ hk_2pi_pos).mp hm_lt
      linarith
    refine ⟨φ, ⟨hφ_nonneg, hφ_le⟩, ?_⟩
    obtain ⟨hnotA, _, hspec, _⟩ := hΛ_ball (wcurve t θ) (hw_ball_r θ)
    have hw_ne : wcurve t θ ≠ 0 := by
      rw [← norm_pos_iff, hw_norm θ]
      exact Real.rpow_pos_of_pos ht_pos _
    have hτw : ((t : ℂ) * Complex.exp (I * (φ : ℂ))) * (wcurve t θ) ^ k = 1 := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : ((t : ℂ) ^ (-(1 : ℂ) / (k : ℂ))) ^ k = (t : ℂ)⁻¹ := by
        rw [cpow_nat_pow, div_mul_cancel₀ _ hk_ne, Complex.cpow_neg_one]
      have h2 : (Complex.exp (I * (θ : ℂ))) ^ k = Complex.exp (I * ((k : ℝ) * θ : ℝ)) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h3 : Complex.exp (I * (φ : ℂ)) * Complex.exp (I * ((k : ℝ) * θ : ℝ)) = 1 := by
        rw [← Complex.exp_add]
        have hexp : I * (φ : ℂ) + I * ((k : ℝ) * θ : ℝ) = ((-m : ℤ) : ℂ) * (2 * π * I) := by
          simp only [φ]
          rw [Int.cast_neg]
          push_cast
          ring
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      calc ((t : ℂ) * Complex.exp (I * (φ : ℂ))) * (wcurve t θ) ^ k
          = ((t : ℂ) * (t : ℂ)⁻¹) *
              (Complex.exp (I * (φ : ℂ)) * Complex.exp (I * ((k : ℝ) * θ : ℝ))) := by
            rw [mul_pow, h1, h2]
            ring
        _ = 1 := by rw [mul_inv_cancel₀ ht_ne, h3, mul_one]
    exact ⟨hspec hw_ne _ hτw, hnotA⟩
  · -- Uniform `O(t ^ (-3 / k))` asymptotic bound
    intro θ
    obtain ⟨_, _, _, hbd⟩ := hΛ_ball (wcurve t θ) (hw_ball_r θ)
    have hw_sq : wcurve t θ ^ 2 =
        (t : ℂ) ^ (-(2 : ℂ) / (k : ℂ)) * Complex.exp (2 * I * (θ : ℂ)) := by
      simp only [wcurve, mul_pow, cpow_nat_pow, Nat.cast_ofNat, ← Complex.exp_nat_mul]
      congr 1
      · congr 1
        ring
      · congr 1
        ring
    have hw_pow3 : ‖wcurve t θ‖ ^ 3 = t ^ (-(3 : ℝ) / (k : ℝ)) := by
      rw [hw_norm θ, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1
      norm_num
      ring
    rw [hw_pow3, hw_sq] at hbd
    simpa [γ, wcurve, mul_assoc] using hbd
  · -- Surjectivity onto perturbed eigenvalues in `Metric.ball ζ ε`
    intro φ z hz_ball hz_spec
    have hz_notA : z ∉ spectrum ℂ A :=
      hε₀_sub (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz_ball) hε_lt))
    have hz_δ : z ∈ Metric.ball ζ δ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) hε_le_δ)
    obtain ⟨w₀, hw₀_ball, hw₀_eq⟩ := hsurj hz_δ
    have hQw₀ : Q (Λ w₀) = w₀ ^ k := (hΛ_ball w₀ hw₀_ball).2.1
    rw [hw₀_eq] at hQw₀
    set τ : ℂ := (t : ℂ) * Complex.exp (I * (φ : ℂ))
    have hdet0 : (z • (1 : Matrix n n ℂ) - perturbMatrix A u v τ).det = 0 := by
      rw [← eval_charpoly_eq_det, ← Polynomial.IsRoot.def, ← mem_spectrum_iff_isRoot_charpoly]
      exact hz_spec
    rw [det_sub_perturbMatrix_eq A u v τ hz_notA] at hdet0
    have hAdet_ne : (z • (1 : Matrix n n ℂ) - A).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_sub_iff_notMem_spectrum]
      exact hz_notA
    have hτQ : τ * Q z = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left hAdet_ne)).symm
    have hτw : τ * w₀ ^ k = 1 := by
      rwa [hQw₀] at hτQ
    have hτ_norm : ‖τ‖ = t := by
      simp only [τ, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have harg : I * (φ : ℂ) = (φ : ℂ) * I := mul_comm _ _
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw₀_norm : ‖w₀‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
      have hnorm_mul : t * ‖w₀‖ ^ k = 1 := by
        calc t * ‖w₀‖ ^ k = ‖τ‖ * ‖w₀ ^ k‖ := by rw [hτ_norm, norm_pow]
          _ = ‖τ * w₀ ^ k‖ := (norm_mul _ _).symm
          _ = 1 := by rw [hτw, norm_one]
      have hwk_eq : ‖w₀‖ ^ k = t⁻¹ := eq_inv_of_mul_eq_one_right hnorm_mul
      calc ‖w₀‖ = (‖w₀‖ ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w₀)]
            have hmul : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 :=
              mul_div_cancel₀ 1 hk_r_pos.ne'
            rw [hmul, Real.rpow_one]
        _ = (t⁻¹) ^ ((1 : ℝ) / (k : ℝ)) := by rw [hwk_eq]
        _ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
            rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
            congr 1
            ring
    set c : ℂ := (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ))
    have hc_norm : ‖c‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
      have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [show c = (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) from rfl, hexp_c, norm_cpow_ofReal ht_ne,
        Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hc_ne : c ≠ 0 := cpow_ne_zero_of_ne ht_ne _
    have hu_norm : ‖w₀ / c‖ = 1 := by
      rw [norm_div, hw₀_norm, hc_norm, div_self (Real.rpow_pos_of_pos ht_pos _).ne']
    obtain ⟨θ, hθ_mem, hθ_exp⟩ := exists_exp_I_mul_eq_of_norm_one hu_norm
    refine ⟨θ, hθ_mem, ?_⟩
    have hw_eq : wcurve t θ = w₀ := by
      change c * Complex.exp (I * (θ : ℂ)) = w₀
      rw [hθ_exp, mul_div_cancel₀ _ hc_ne]
    rw [show γ t θ = Λ (wcurve t θ) from rfl, hw_eq, hw₀_eq]

/-- Polar-coordinate Puiseux asymptotic expansion, continuity, and cyclic monodromy of the `k`
eigenvalue branches around `ζ` along the circle `τ = t * exp (I * θ)` as `θ → 2 * π`. -/
theorem polar_monodromy_at_root (A : Matrix n n ℂ) (u v : n → ℂ) {ζ : ℂ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_mult : (perturbPoly A u v).rootMultiplicity ζ = k)
    (hmin : (minpoly ℂ A).eval ζ ≠ 0) :
    ∃ T₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ lamPolar : Fin k → ℝ → ℝ → ℂ,
      ∀ t > T₀,
        (∀ j : Fin k, Continuous (fun θ : ℝ ↦ lamPolar j t θ)) ∧
        (∀ (j : Fin k) (θ : ℝ), lamPolar j t θ ∈
          spectrum ℂ (perturbMatrix A u v (t * Complex.exp (I * θ))) \ spectrum ℂ A) ∧
        (∀ θ : ℝ, Pairwise (fun j₁ j₂ ↦ lamPolar j₁ t θ ≠ lamPolar j₂ t θ)) ∧
        (∀ (j : Fin k) (θ : ℝ),
          (let w : ℂ :=
            (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) *
              Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ))
          ‖lamPolar j t θ -
            (ζ - puiseuxRootCoeffOne A u v ζ k * w -
              puiseuxRootCoeffTwo A u v ζ k * w ^ 2)‖ ≤
            C * t ^ (-(3 : ℝ) / (k : ℝ)))) ∧
        (∀ (j : Fin k) (hj : (j : ℕ) + 1 < k),
          Filter.Tendsto (fun θ : ℝ ↦ lamPolar j t θ) (nhds (2 * π))
            (nhds (lamPolar ⟨(j : ℕ) + 1, hj⟩ t 0))) ∧
        Filter.Tendsto
          (fun θ : ℝ ↦ lamPolar ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ t θ)
          (nhds (2 * π)) (nhds (lamPolar ⟨0, hk_pos⟩ t 0)) := by
  obtain ⟨r, hr_pos, C, hC_nonneg, Λ, hΛ_an, _, hΛ_inj, hΛ_ball, _⟩ :=
    exists_puiseux_branch_at_root A u v hk_pos hk_mult hmin
  obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := Metric.eventually_nhds_iff.mp hΛ_an.eventually_analyticAt
  set r' : ℝ := min r r₁
  have hr'_pos : 0 < r' := lt_min hr_pos hr₁_pos
  set T₀ : ℝ := r' ^ (-(k : ℝ))
  have hT₀_pos : 0 < T₀ := Real.rpow_pos_of_pos hr'_pos _
  let wPolar : Fin k → ℝ → ℝ → ℂ := fun j t θ ↦
    (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) *
      Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ))
  let lamPolar : Fin k → ℝ → ℝ → ℂ := fun j t θ ↦ Λ (wPolar j t θ)
  refine ⟨T₀, hT₀_pos, C, hC_nonneg, lamPolar, fun t ht_gt ↦ ?_⟩
  have ht_pos : 0 < t := lt_trans hT₀_pos ht_gt
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hexp_neg : -(1 : ℝ) / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_r_pos
  have hw_norm : ∀ (j : Fin k) (θ : ℝ), ‖wPolar j t θ‖ = t ^ (-(1 : ℝ) / (k : ℝ)) := by
    intro j θ
    simp only [wPolar, norm_mul]
    have harg : -I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ) =
        (((-(θ + 2 * π * (j : ℝ)) / (k : ℝ) : ℝ) : ℂ)) * I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_c : -(1 : ℂ) / (k : ℂ) = (((-(1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp_c, norm_cpow_ofReal ht_ne, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hw_pow3 : (t ^ (-(1 : ℝ) / (k : ℝ))) ^ 3 = t ^ (-(3 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    congr 1
    norm_num
    ring
  have hw_lt_r' : ∀ (j : Fin k) (θ : ℝ), ‖wPolar j t θ‖ < r' := by
    intro j θ
    rw [hw_norm j θ]
    calc t ^ (-(1 : ℝ) / (k : ℝ))
        < T₀ ^ (-(1 : ℝ) / (k : ℝ)) :=
          Real.rpow_lt_rpow_of_neg hT₀_pos ht_gt hexp_neg
      _ = (r' ^ (-(k : ℝ))) ^ (-(1 : ℝ) / (k : ℝ)) := rfl
      _ = r' ^ ((-(k : ℝ)) * (-(1 : ℝ) / (k : ℝ))) :=
          (Real.rpow_mul hr'_pos.le _ _).symm
      _ = r' ^ (1 : ℝ) := by
          congr 1
          field_simp
      _ = r' := Real.rpow_one r'
  have hw_ball_r : ∀ (j : Fin k) (θ : ℝ), wPolar j t θ ∈ Metric.ball (0 : ℂ) r := fun j θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' j θ) (min_le_left _ _))
  have hw_ball_r₁ : ∀ (j : Fin k) (θ : ℝ), wPolar j t θ ∈ Metric.ball (0 : ℂ) r₁ := fun j θ ↦
    Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (hw_lt_r' j θ) (min_le_right _ _))
  have hw_cont : ∀ j : Fin k, Continuous (fun θ : ℝ ↦ lamPolar j t θ) := by
    intro j
    have hwc : Continuous (fun θ : ℝ ↦ wPolar j t θ) := by
      change Continuous fun θ : ℝ ↦
        (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) *
          Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ))
      fun_prop
    rw [continuous_iff_continuousAt]
    intro θ
    exact (hr₁_an (Metric.mem_ball.mp (hw_ball_r₁ j θ))).continuousAt.comp hwc.continuousAt
  refine ⟨hw_cont, ?_, ?_, ?_, ?_, ?_⟩
  · -- Spectrum membership for all `j` and `θ`
    intro j θ
    obtain ⟨hnotA, _, hspec, _⟩ := hΛ_ball (wPolar j t θ) (hw_ball_r j θ)
    have hw_ne : wPolar j t θ ≠ 0 := by
      rw [← norm_pos_iff, hw_norm j θ]
      exact Real.rpow_pos_of_pos ht_pos _
    have hτw : ((t : ℂ) * Complex.exp (I * (θ : ℂ))) * (wPolar j t θ) ^ k = 1 := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : ((t : ℂ) ^ (-(1 : ℂ) / (k : ℂ))) ^ k = (t : ℂ)⁻¹ := by
        rw [cpow_nat_pow, div_mul_cancel₀ _ hk_ne, Complex.cpow_neg_one]
      have h2 : (Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ))) ^ k =
          Complex.exp (-(I * (θ : ℂ))) := by
        rw [← Complex.exp_nat_mul]
        have hexp : (k : ℂ) * (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ)) =
            -(I * (θ : ℂ)) + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
          rw [Int.cast_neg, Int.cast_natCast]
          field_simp
          ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      calc ((t : ℂ) * Complex.exp (I * (θ : ℂ))) * (wPolar j t θ) ^ k
          = ((t : ℂ) * (t : ℂ)⁻¹) *
              (Complex.exp (I * (θ : ℂ)) * Complex.exp (-(I * (θ : ℂ)))) := by
            dsimp only [wPolar]
            rw [mul_pow, h1, h2]
            ring
        _ = 1 := by
            rw [mul_inv_cancel₀ ht_ne, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
              mul_one]
    exact ⟨hspec hw_ne _ hτw, hnotA⟩
  · -- Pairwise distinctness for every `θ`
    intro θ j₁ j₂ hij hEq
    have hw_eq := hΛ_inj (hw_ball_r j₁ θ) (hw_ball_r j₂ θ) hEq
    have hc_ne : (t : ℂ) ^ (-(1 : ℂ) / (k : ℂ)) ≠ 0 := cpow_ne_zero_of_ne ht_ne _
    have hexp_eq := mul_left_cancel₀ hc_ne hw_eq
    have hsplit : ∀ j : Fin k,
        Complex.exp (-I * ((θ : ℂ) + 2 * π * (j : ℂ)) / (k : ℂ)) =
          Complex.exp (-I * (θ : ℂ) / (k : ℂ)) *
            (Complex.exp (2 * π * I * (j : ℂ) / (k : ℂ)))⁻¹ := by
      intro j
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      ring
    rw [hsplit j₁, hsplit j₂] at hexp_eq
    have hinv := mul_left_cancel₀ (Complex.exp_ne_zero _) hexp_eq
    exact hij (exp_two_pi_mul_I_div_inj hk_pos (inv_inj.mp hinv))
  · -- Polar Puiseux asymptotic bound around `ζ`
    intro j θ
    obtain ⟨_, _, _, hbd⟩ := hΛ_ball (wPolar j t θ) (hw_ball_r j θ)
    rw [hw_norm j θ, hw_pow3] at hbd
    exact hbd
  · -- Monodromy `j → j + 1` for `j + 1 < k`
    intro j hj
    have hlim : lamPolar j t (2 * π) = lamPolar ⟨(j : ℕ) + 1, hj⟩ t 0 := by
      simp only [lamPolar, wPolar]
      congr 2
      congr 1
      push_cast
      ring
    rw [← hlim]
    exact (hw_cont j).continuousAt
  · -- Monodromy `k - 1 → 0`
    have hlim : lamPolar ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ t (2 * π) =
        lamPolar ⟨0, hk_pos⟩ t 0 := by
      simp only [lamPolar, wPolar]
      congr 2
      have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : -I * (((2 * π : ℝ) : ℂ) + 2 * π * ((k - 1 : ℕ) : ℂ)) / (k : ℂ) =
          -I * (((0 : ℝ) : ℂ) + 2 * π * ((0 : ℕ) : ℂ)) / (k : ℂ) +
            ((-1 : ℤ) : ℂ) * (2 * π * I) := by
        rw [hk1, Int.cast_neg, Int.cast_one]
        push_cast
        field_simp
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [← hlim]
    exact (hw_cont ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).continuousAt

end MainTheoremAndMonodromy

end Papers.arxiv_2203_07811
