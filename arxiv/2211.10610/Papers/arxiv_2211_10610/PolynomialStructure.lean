/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_10610.PolyAlgebra

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jet Calculus and Polynomial Structure for the Slow Roll Expansion

This file develops the analytic jet-evaluation calculus and polynomial structure theorems from
Section 4 of Calin Iuliu Lazaroiu, *On the slow roll expansion of one-field cosmological models*
(`arXiv:2211.10610v1`).

## Main declarations

* `evalJet`, `evalJetQ`, `hasDerivAt_evalJet`, `hasDerivAt_evalJet_div_zpow`, `opDeltaGen`,
  `iteratedDeriv_evalJet_div_zpow`: evaluation of jet polynomials along smooth univariate
  functions and differentiation identities for `T / f^α`.
* `hasVarsLe_hjPoly`, `opD_hjPoly_eq`, `isBihomogeneous_hjPoly`, `hasX0ExponentLe_opD_hjPoly`,
  `hasX0ExponentLt_hjPoly`, `mem_support_hjPoly_conditions`, `fRatFn_bihomogeneous`: variable
  bounds, bigrading, and `X_0`-degree bounds for `Q_n` and `f_n`.
* `iteratedDeriv_real_sqrt`, `lemma_DerSqrtPhi`, `iteratedDeriv_sqrt_two_mul`,
  `hasVarsLe_sqrtJetPoly`, `isBihomogeneous_sqrtJetPoly`, `hasX0ExponentLt_sqrtJetPoly`,
  `cor_jsqrt`, `gRatComp_bihomogeneous`: higher derivatives of `√Φ` and `√(2Φ)`, structure of
  `R_n`, and `g_n` homogeneity.
* `hasVarsLe_ratJetPoly`, `isBihomogeneous_ratJetPoly`, `hasX0ExponentLt_ratJetPoly`,
  `vRatFn_eq_eval_hjPoly_gRat`, `vRatFn_bihomogeneous`: structure of `S_n` and `v_n`.

## Source correspondence

* `single.tex` (`sec:deformed`, eqs. `Dfrac`, `Dfrack`, `Dn`,
  `kconds`, `sqrtder`, `jg`, `gn`, `vnf`, `vn`, `Sn`, `vnR`; `prop:HJpoly`, `rem:admissibleQ`,
  `cor:f`, `lemma:DerSqrtPhi`, `rem:admissibleR`, `cor:jsqrt`, `prop:ExpPhi`).
-/

public section

namespace Papers.arxiv_2211_10610

open Finset MvPolynomial
open scoped ContDiff Nat Topology

/-! ### 1. Jet evaluation, `D(α)` differentiation, and `Δ_{n,k}` -/

/-- Evaluation of a real jet polynomial `p ∈ ℝ[X_0, X_1, ...]` on the infinite jet of
`f : ℝ → ℝ` at `x`. -/
noncomputable def evalJet (p : MvPolynomial ℕ ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  MvPolynomial.eval (fun k ↦ iteratedDeriv k f x) p

theorem evalJet_def (p : MvPolynomial ℕ ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet p f x = MvPolynomial.eval (fun k ↦ iteratedDeriv k f x) p := by rfl

@[simp]
theorem evalJet_zero (f : ℝ → ℝ) (x : ℝ) : evalJet 0 f x = 0 := by simp [evalJet_def]

@[simp]
theorem evalJet_one (f : ℝ → ℝ) (x : ℝ) : evalJet 1 f x = 1 := by simp [evalJet_def]

@[simp]
theorem evalJet_C (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : evalJet (C r) f x = r := by simp [evalJet_def]

@[simp]
theorem evalJet_X (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet (X k) f x = iteratedDeriv k f x := by simp [evalJet_def]

@[simp]
theorem evalJet_add (p q : MvPolynomial ℕ ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet (p + q) f x = evalJet p f x + evalJet q f x := by simp [evalJet_def, eval_add]

@[simp]
theorem evalJet_sub (p q : MvPolynomial ℕ ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet (p - q) f x = evalJet p f x - evalJet q f x := by simp [evalJet_def]

@[simp]
theorem evalJet_neg (p : MvPolynomial ℕ ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet (-p) f x = -evalJet p f x := by simp [evalJet_def]

@[simp]
theorem evalJet_mul (p q : MvPolynomial ℕ ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet (p * q) f x = evalJet p f x * evalJet q f x := by simp [evalJet_def, eval_mul]

@[simp]
theorem evalJet_smul (r : ℝ) (p : MvPolynomial ℕ ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet (r • p) f x = r * evalJet p f x := by simp [evalJet_def]

@[simp]
theorem evalJet_pow (p : MvPolynomial ℕ ℝ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    evalJet (p ^ k) f x = evalJet p f x ^ k := by simp [evalJet_def, eval_pow]

@[simp]
theorem evalJet_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial ℕ ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    evalJet (∑ i ∈ s, p i) f x = ∑ i ∈ s, evalJet (p i) f x := by simp [evalJet_def]

@[simp]
theorem evalJet_prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial ℕ ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    evalJet (∏ i ∈ s, p i) f x = ∏ i ∈ s, evalJet (p i) f x := by simp [evalJet_def]

/-- Evaluation of a rational jet polynomial `p ∈ ℚ[X_0, X_1, ...]` on the infinite jet of
`f : ℝ → ℝ` at `x`. -/
noncomputable def evalJetQ (p : MvPolynomial ℕ ℚ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  evalJet (MvPolynomial.map (algebraMap ℚ ℝ) p) f x

theorem evalJetQ_def (p : MvPolynomial ℕ ℚ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ p f x = evalJet (MvPolynomial.map (algebraMap ℚ ℝ) p) f x := by rfl

theorem evalJetQ_eq_eval₂ (p : MvPolynomial ℕ ℚ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ p f x = MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun k ↦ iteratedDeriv k f x) p := by
  rw [evalJetQ_def, evalJet_def, MvPolynomial.eval_map]

@[simp]
theorem evalJetQ_zero (f : ℝ → ℝ) (x : ℝ) : evalJetQ 0 f x = 0 := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_one (f : ℝ → ℝ) (x : ℝ) : evalJetQ 1 f x = 1 := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_C (q : ℚ) (f : ℝ → ℝ) (x : ℝ) : evalJetQ (C q) f x = (q : ℝ) := by
  simp [evalJetQ_def]

@[simp]
theorem evalJetQ_X (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (X k) f x = iteratedDeriv k f x := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_add (p q : MvPolynomial ℕ ℚ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (p + q) f x = evalJetQ p f x + evalJetQ q f x := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_sub (p q : MvPolynomial ℕ ℚ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (p - q) f x = evalJetQ p f x - evalJetQ q f x := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_neg (p : MvPolynomial ℕ ℚ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (-p) f x = -evalJetQ p f x := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_mul (p q : MvPolynomial ℕ ℚ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (p * q) f x = evalJetQ p f x * evalJetQ q f x := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_pow (p : MvPolynomial ℕ ℚ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (p ^ k) f x = evalJetQ p f x ^ k := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial ℕ ℚ)
    (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (∑ i ∈ s, p i) f x = ∑ i ∈ s, evalJetQ (p i) f x := by simp [evalJetQ_def]

@[simp]
theorem evalJetQ_prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial ℕ ℚ)
    (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ (∏ i ∈ s, p i) f x = ∏ i ∈ s, evalJetQ (p i) f x := by simp [evalJetQ_def]

private lemma hasDerivAt_iteratedDeriv_of_lt {m j : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) f x) (hj : j ≤ m) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  have hlt : (j : ℕ∞ω) < ((m + 1 : ℕ) : ℕ∞ω) := Nat.cast_lt.mpr (Nat.lt_succ_of_le hj)
  have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin j f Set.univ) Set.univ x :=
    hf.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin hlt
      (by simp [uniqueDiffOn_univ])
  rw [iteratedDerivWithin_univ, differentiableWithinAt_univ] at hd
  simpa [iteratedDeriv_succ] using hd.hasDerivAt

private lemma hasDerivAt_prod_X_pow {s : Finset ℕ} {e : ℕ → ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ j ∈ s, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x) :
    HasDerivAt (fun t ↦ ∏ j ∈ s, iteratedDeriv j f t ^ e j)
      (evalJet (jetDeriv ℝ (∏ j ∈ s, (X j : MvPolynomial ℕ ℝ) ^ e j)) f x) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : MvPolynomial ℕ ℝ) = C 1 from rfl, jetDeriv_C, evalJet_zero]
    exact hasDerivAt_const x 1
  | insert j s hjs ih =>
    have hj := hf j (Finset.mem_insert_self _ _)
    have hs := ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    have hj_pow : HasDerivAt (fun t ↦ iteratedDeriv j f t ^ e j)
        (evalJet (jetDeriv ℝ ((X j : MvPolynomial ℕ ℝ) ^ e j)) f x) x := by
      have h1 := hj.fun_pow (e j)
      have h2 : evalJet (jetDeriv ℝ ((X j : MvPolynomial ℕ ℝ) ^ e j)) f x =
          (e j : ℝ) * iteratedDeriv j f x ^ (e j - 1) * iteratedDeriv (j + 1) f x := by
        rw [(jetDeriv ℝ).leibniz_pow (X j) (e j), jetDeriv_X, smul_eq_mul]
        simp [evalJet_def, mul_assoc]
      rwa [h2]
    have hmul := hj_pow.fun_mul hs
    have hEqFun : (fun t ↦ ∏ k ∈ insert j s, iteratedDeriv k f t ^ e k) =
        fun t ↦ iteratedDeriv j f t ^ e j * ∏ k ∈ s, iteratedDeriv k f t ^ e k := by
      ext t; exact Finset.prod_insert hjs
    have hEqDeriv :
        evalJet (jetDeriv ℝ (∏ k ∈ insert j s, (X k : MvPolynomial ℕ ℝ) ^ e k)) f x =
          evalJet (jetDeriv ℝ ((X j : MvPolynomial ℕ ℝ) ^ e j)) f x *
              (∏ k ∈ s, iteratedDeriv k f x ^ e k) +
            iteratedDeriv j f x ^ e j *
              evalJet (jetDeriv ℝ (∏ k ∈ s, (X k : MvPolynomial ℕ ℝ) ^ e k)) f x := by
      simp only [Finset.prod_insert hjs, (jetDeriv ℝ).leibniz, smul_eq_mul, evalJet_add,
        evalJet_mul, evalJet_prod, evalJet_pow, evalJet_X]
      ring
    rwa [hEqFun, hEqDeriv]

private lemma hasDerivAt_evalJet_of_forall_vars {p : MvPolynomial ℕ ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ j ∈ p.vars, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x) :
    HasDerivAt (fun t ↦ evalJet p f t) (evalJet (jetDeriv ℝ p) f x) x := by
  classical
  have hsum : HasDerivAt
      (fun t ↦ ∑ d ∈ p.support, evalJet (C (p.coeff d) * ∏ j ∈ d.support, X j ^ d j) f t)
      (∑ d ∈ p.support, evalJet (jetDeriv ℝ (C (p.coeff d) * ∏ j ∈ d.support, X j ^ d j)) f x)
      x := by
    refine HasDerivAt.fun_sum fun d hd ↦ ?_
    have hprod := hasDerivAt_prod_X_pow (e := d) (f := f) (x := x) fun j hj ↦
      hf j ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)
    have hcm := hprod.const_mul (p.coeff d)
    have heq_f : evalJet (C (p.coeff d) * ∏ j ∈ d.support, X j ^ d j) f =
        fun t ↦ p.coeff d * ∏ j ∈ d.support, iteratedDeriv j f t ^ d j := by
      ext t; simp only [evalJet_mul, evalJet_C, evalJet_prod, evalJet_pow, evalJet_X]
    have heq_d :
        evalJet (jetDeriv ℝ (C (p.coeff d) * ∏ j ∈ d.support, X j ^ d j)) f x =
          p.coeff d * evalJet (jetDeriv ℝ (∏ j ∈ d.support, X j ^ d j)) f x := by
      rw [(jetDeriv ℝ).leibniz, jetDeriv_C, smul_zero, add_zero, smul_eq_mul, evalJet_mul,
        evalJet_C]
    rw [← heq_f, ← heq_d] at hcm
    exact hcm
  have hp_eq : (fun t ↦ evalJet p f t) =
      fun t ↦ ∑ d ∈ p.support, evalJet (C (p.coeff d) * ∏ j ∈ d.support, X j ^ d j) f t := by
    ext t
    conv_lhs => rw [MvPolynomial.as_sum p, evalJet_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  have hd_eq : evalJet (jetDeriv ℝ p) f x =
      ∑ d ∈ p.support, evalJet (jetDeriv ℝ (C (p.coeff d) * ∏ j ∈ d.support, X j ^ d j)) f x := by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum, evalJet_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rwa [hp_eq, hd_eq]

/-- Derivative of `t ↦ evalJet p f t` when `hasVarsLe p m` and `f` is `C^(m+1)` at `x`. -/
theorem hasDerivAt_evalJet_of_hasVarsLe {p : MvPolynomial ℕ ℝ} {m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hp : hasVarsLe p m) (hf : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) f x) :
    HasDerivAt (fun t ↦ evalJet p f t) (evalJet (jetDeriv ℝ p) f x) x :=
  hasDerivAt_evalJet_of_forall_vars fun _ hj ↦
    hasDerivAt_iteratedDeriv_of_lt hf
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hp.vars_subset_range hj)))

/-- Derivative of `t ↦ evalJet p f t` for any smooth function `f : ℝ → ℝ`. -/
theorem hasDerivAt_evalJet (p : MvPolynomial ℕ ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (fun t ↦ evalJet p f t) (evalJet (jetDeriv ℝ p) f x) x := by
  refine hasDerivAt_evalJet_of_forall_vars fun j _ ↦ ?_
  have hd := hf.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))
  simpa [iteratedDeriv_succ] using (hd x).hasDerivAt

private lemma hasDerivAt_evalJet_div_zpow_aux {p : MvPolynomial ℕ ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hp_d : HasDerivAt (fun t ↦ evalJet p f t) (evalJet (jetDeriv ℝ p) f x) x)
    (hf_d : HasDerivAt f (iteratedDeriv 1 f x) x) (hx : f x ≠ 0) (α : ℤ) :
    HasDerivAt (fun t ↦ evalJet p f t / f t ^ α)
      (evalJet (opD ℝ α p) f x / f x ^ (α + 1)) x := by
  have hpow_d : HasDerivAt (fun t ↦ f t ^ α)
      ((α : ℝ) * f x ^ (α - 1) * iteratedDeriv 1 f x) x :=
    (hasDerivAt_zpow α (f x) (Or.inl hx)).comp x hf_d
  have hdiv := hp_d.div hpow_d (zpow_ne_zero α hx)
  convert hdiv using 1
  rw [opD_apply, evalJet_sub, evalJet_mul, evalJet_X, evalJet_smul, evalJet_mul, evalJet_X,
    iteratedDeriv_zero, zpow_sub₀ hx, zpow_add₀ hx, zpow_one]
  have hz : f x ^ α ≠ 0 := zpow_ne_zero α hx
  field_simp

/-- Quotients of jet polynomials by integer powers (`\eqref{Dfrac}`), local `C^(m+1)` form. -/
theorem hasDerivAt_evalJet_div_zpow_of_hasVarsLe {p : MvPolynomial ℕ ℝ} {m : ℕ}
    (hp : hasVarsLe p m) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) f x) (hx : f x ≠ 0) (α : ℤ) :
    HasDerivAt (fun t ↦ evalJet p f t / f t ^ α)
      (evalJet (opD ℝ α p) f x / f x ^ (α + 1)) x :=
  hasDerivAt_evalJet_div_zpow_aux (hasDerivAt_evalJet_of_hasVarsLe hp hf)
    (by simpa using hasDerivAt_iteratedDeriv_of_lt hf (Nat.zero_le m)) hx α

/-- Quotients of jet polynomials by integer powers (`\eqref{Dfrac}`) for smooth `f`. -/
theorem hasDerivAt_evalJet_div_zpow (p : MvPolynomial ℕ ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx : f x ≠ 0) (α : ℤ) :
    HasDerivAt (fun t ↦ evalJet p f t / f t ^ α)
      (evalJet (opD ℝ α p) f x / f x ^ (α + 1)) x :=
  hasDerivAt_evalJet_div_zpow_aux (hasDerivAt_evalJet p hf x) (by
    have hd := hf.differentiable_iteratedDeriv 0 (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 0))
    simpa [iteratedDeriv_succ] using (hd x).hasDerivAt) hx α

/-- Generalized iterated differential operator `Δ_k(α)` defined recursively by `Δ_0(α) = id`
and `Δ_{k+1}(α) = D(α + k) ∘ Δ_k(α)`. -/
noncomputable def opDeltaGen (R : Type*) [CommRing R] (α : ℤ) :
    ℕ → MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R
  | 0 => LinearMap.id
  | k + 1 => (opD R (α + (k : ℤ))).comp (opDeltaGen R α k)

@[simp]
theorem opDeltaGen_zero (R : Type*) [CommRing R] (α : ℤ) (T : MvPolynomial ℕ R) :
    opDeltaGen R α 0 T = T := by rw [opDeltaGen]; rfl

theorem opDeltaGen_succ (R : Type*) [CommRing R] (α : ℤ) (k : ℕ) (T : MvPolynomial ℕ R) :
    opDeltaGen R α (k + 1) T = opD R (α + (k : ℤ)) (opDeltaGen R α k T) := by
  rw [opDeltaGen]; rfl

@[simp]
theorem opDeltaGen_one (R : Type*) [CommRing R] (α : ℤ) (T : MvPolynomial ℕ R) :
    opDeltaGen R α 1 T = opD R α T := by
  rw [opDeltaGen_succ, opDeltaGen_zero]
  simp

theorem opDeltaGen_succ_right (R : Type*) [CommRing R] (α : ℤ) (k : ℕ)
    (T : MvPolynomial ℕ R) :
    opDeltaGen R (α + 1) k (opD R α T) = opDeltaGen R α (k + 1) T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [opDeltaGen_succ, opDeltaGen_succ, ih, Nat.cast_add, Nat.cast_one]
    have hexp : α + 1 + (k : ℤ) = α + ((k : ℤ) + 1) := by ring
    rw [hexp]

theorem opDeltaGen_eq_opDelta (R : Type*) [CommRing R] (n k : ℕ) (T : MvPolynomial ℕ R) :
    opDeltaGen R (2 * (n : ℤ) - 1) k T = opDelta R n k T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [opDeltaGen_succ, opDelta_succ, ih]
    have hexp : 2 * (n : ℤ) - 1 + (k : ℤ) = 2 * (n : ℤ) + (k : ℤ) - 1 := by ring
    rw [hexp]

theorem opDeltaGen_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (α : ℤ)
    (k : ℕ) (T : MvPolynomial ℕ R) :
    opDeltaGen S α k (MvPolynomial.map f T) = MvPolynomial.map f (opDeltaGen R α k T) := by
  induction k with
  | zero => simp
  | succ k ih => simp [opDeltaGen_succ, ih, opD_map]

theorem IsBihomogeneous.opDeltaGen {R : Type*} [CommRing R] {p : MvPolynomial ℕ R}
    {d w : ℕ} (hp : IsBihomogeneous p d w) (α : ℤ) (k : ℕ) :
    IsBihomogeneous (Papers.arxiv_2211_10610.opDeltaGen R α k p) (d + k) (w + k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih => rw [opDeltaGen_succ, ← add_assoc, ← add_assoc]; exact ih.opD _

theorem hasVarsLe.opDeltaGen {R : Type*} [CommRing R] {p : MvPolynomial ℕ R} {m : ℕ}
    (hp : hasVarsLe p m) (α : ℤ) (k : ℕ) :
    hasVarsLe (Papers.arxiv_2211_10610.opDeltaGen R α k p) (m + k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih => rw [opDeltaGen_succ, ← add_assoc]; exact ih.opD _

/-- Iterated differentiation formula for `T / f^α` (`\eqref{Dfrack}`), local `C^(m+k)` form. -/
theorem iteratedDeriv_evalJet_div_zpow_of_hasVarsLe {p : MvPolynomial ℕ ℝ} {m : ℕ}
    (hp : hasVarsLe p m) {f : ℝ → ℝ} {x : ℝ} (k : ℕ)
    (hf : ContDiffAt ℝ ((m + k : ℕ) : ℕ∞ω) f x) (hx : f x ≠ 0) (α : ℤ) :
    iteratedDeriv k (fun t ↦ evalJet p f t / f t ^ α) x =
      evalJet (opDeltaGen ℝ α k p) f x / f x ^ (α + (k : ℤ)) := by
  induction k generalizing p m α with
  | zero => simp
  | succ k ih =>
    have hderiv_ev : deriv (fun t ↦ evalJet p f t / f t ^ α) =ᶠ[𝓝 x]
        fun t ↦ evalJet (opD ℝ α p) f t / f t ^ (α + 1) := by
      have hne : ((m + (k + 1) : ℕ) : ℕ∞ω) ≠ ∞ :=
        ne_of_lt (by norm_cast; exact ENat.natCast_lt_top _)
      filter_upwards [hf.eventually hne, hf.continuousAt.eventually_ne hx] with t hft hnt
      exact (hasDerivAt_evalJet_div_zpow_of_hasVarsLe hp
        (hft.of_le (Nat.cast_le.mpr (by omega))) hnt α).deriv
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
    have hf' : ContDiffAt ℝ (((m + 1) + k : ℕ) : ℕ∞ω) f x :=
      hf.of_le (Nat.cast_le.mpr (by omega))
    rw [ih (hp.opD α) hf' (α + 1), opDeltaGen_succ_right, Nat.cast_add, Nat.cast_one]
    have hexp : α + 1 + (k : ℤ) = α + ((k : ℤ) + 1) := by ring
    rw [hexp]

/-- Iterated differentiation formula for `T / f^α` (`\eqref{Dfrack}`) for smooth `f`. -/
theorem iteratedDeriv_evalJet_div_zpow (p : MvPolynomial ℕ ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx : f x ≠ 0) (α : ℤ) (k : ℕ) :
    iteratedDeriv k (fun t ↦ evalJet p f t / f t ^ α) x =
      evalJet (opDeltaGen ℝ α k p) f x / f x ^ (α + (k : ℤ)) := by
  induction k generalizing p α with
  | zero => simp
  | succ k ih =>
    have hderiv_ev : deriv (fun t ↦ evalJet p f t / f t ^ α) =ᶠ[𝓝 x]
        fun t ↦ evalJet (opD ℝ α p) f t / f t ^ (α + 1) := by
      filter_upwards [hf.continuous.continuousAt.eventually_ne hx] with t hnt
      exact (hasDerivAt_evalJet_div_zpow p hf hnt α).deriv
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k, ih (opD ℝ α p) (α + 1),
      opDeltaGen_succ_right, Nat.cast_add, Nat.cast_one]
    have hexp : α + 1 + (k : ℤ) = α + ((k : ℤ) + 1) := by ring
    rw [hexp]

/-- Specialization of `iteratedDeriv_evalJet_div_zpow` to `opDelta ℝ n k` at `α = 2n - 1`. -/
theorem iteratedDeriv_evalJet_div_zpow_opDelta (p : MvPolynomial ℕ ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx : f x ≠ 0) (n k : ℕ) :
    iteratedDeriv k (fun t ↦ evalJet p f t / f t ^ (2 * (n : ℤ) - 1)) x =
      evalJet (opDelta ℝ n k p) f x / f x ^ (2 * (n : ℤ) + (k : ℤ) - 1) := by
  rw [iteratedDeriv_evalJet_div_zpow p hf hx (2 * (n : ℤ) - 1) k, opDeltaGen_eq_opDelta]
  have hexp : 2 * (n : ℤ) - 1 + (k : ℤ) = 2 * (n : ℤ) + (k : ℤ) - 1 := by ring
  rw [hexp]

/-! ### 2. Properties of `hjPoly` (`Q_n`), bihomogeneous scaling, and `fRatFn` -/

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext j
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma eval_bihomogeneous_scale {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R}
    {d w : ℕ} (hp : IsBihomogeneous p d w) (c κ : R) (v : ℕ → R) :
    MvPolynomial.eval (fun j ↦ c * κ ^ j * v j) p = c ^ d * κ ^ w * MvPolynomial.eval v p := by
  rw [isBihomogeneous_iff] at hp
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hene : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hdeg : ∑ j ∈ e.support, e j = d := by
    have h1 := hp.1 hene
    simpa [Finsupp.weight_apply, Finsupp.sum, jetDegWeight_apply, smul_eq_mul] using h1
  have hord : ∑ j ∈ e.support, e j * j = w := by
    have h2 := hp.2 hene
    simpa [Finsupp.weight_apply, Finsupp.sum, jetOrdWeight_apply, smul_eq_mul] using h2
  have hprod : ∏ j ∈ e.support, (c * κ ^ j * v j) ^ e j =
      (∏ j ∈ e.support, c ^ e j) * (∏ j ∈ e.support, κ ^ (e j * j)) *
        (∏ j ∈ e.support, v j ^ e j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm j (e j)]
  rw [hprod, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdeg, hord]
  ring

/-- Variable index bound `Q_n ∈ ℚ[X_0, ..., X_n]`. -/
theorem hasVarsLe_hjPoly (n : ℕ) : hasVarsLe (hjPoly n) n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero =>
    rw [hjPoly_zero]
    exact hasVarsLe_C 1 0
  | succ m =>
    rw [hjPoly_succ]
    refine hasVarsLe.sum _ _ fun k hk ↦ (hasVarsLe.sum _ _ fun s hs ↦ ?_).C_mul _
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    refine hasVarsLe.prod _ _ fun i _ ↦ ?_
    have hsle : s i ≤ m := by have := compTuples_apply_le hs i; omega
    exact ((ih (s i) (Nat.lt_succ_of_le hsle)).opD _).mono (by omega)

/-- Expansion of `D(2n - 1) Q_n` separating the `X_0`-derivative term (`rem:Dn`). -/
theorem opD_hjPoly_eq (n : ℕ) :
    opD ℚ (2 * (n : ℤ) - 1) (hjPoly n) =
      X 1 * (X 0 * pderiv 0 (hjPoly n) - ((2 * (n : ℤ) - 1 : ℤ) : ℚ) • hjPoly n) +
        X 0 * ∑ j ∈ Finset.Icc 1 n, X (j + 1) * pderiv j (hjPoly n) := by
  rw [opD_apply, jetDeriv_eq_sum_pderiv (hasVarsLe_hjPoly n), range_succ_eq_insert_Icc,
    Finset.sum_insert (by simp), zero_add, mul_add, mul_sub, mul_smul_comm]
  ring

/-- Bihomogeneity of `Q_n` of bidegree `(2n, 2n)` (`prop:HJpoly`, part 1). -/
theorem isBihomogeneous_hjPoly (n : ℕ) : IsBihomogeneous (hjPoly n) (2 * n) (2 * n) := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => rw [hjPoly_zero, mul_zero]; exact isBihomogeneous_one
  | succ m =>
    rw [hjPoly_succ]
    refine IsBihomogeneous.sum _ _ _ _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
    refine (IsBihomogeneous.sum _ _ _ _ fun s hs ↦ ?_).C_mul _
    have hprod := IsBihomogeneous.prod (Finset.univ : Finset (Fin (2 * k)))
      (fun i ↦ opD ℚ (2 * (s i : ℤ) - 1) (hjPoly (s i)))
      (fun i ↦ 2 * s i + 1) (fun i ↦ 2 * s i + 1) fun i _ ↦ ?_
    · have hsum : ∑ i : Fin (2 * k), (2 * s i + 1) = 2 * (m + 1) := by
        have hs_sum : ∑ i : Fin (2 * k), s i = m + 1 - k := mem_compTuples_iff.mp hs
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      rwa [hsum] at hprod
    · have hsle : s i ≤ m := by have := compTuples_apply_le hs i; omega
      exact (ih (s i) (Nat.lt_succ_of_le hsle)).opD _

private lemma hasX0ExponentLt_mono {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {a b : ℕ}
    (hp : hasX0ExponentLt p a) (hab : a ≤ b) : hasX0ExponentLt p b :=
  (hasX0ExponentLt_iff p b).mpr fun _ hd ↦ lt_of_lt_of_le ((hasX0ExponentLt_iff p a).mp hp hd) hab

private lemma hasX0ExponentLt.le {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {m : ℕ}
    (hp : hasX0ExponentLt p m) : hasX0ExponentLe p m :=
  (hasX0ExponentLe_iff p m).mpr fun _ hd ↦ ((hasX0ExponentLt_iff p m).mp hp hd).le

private lemma hasX0ExponentLe_C {R : Type*} [CommSemiring R] (r : R) (m : ℕ) :
    hasX0ExponentLe (C r : MvPolynomial ℕ R) m := by
  rw [hasX0ExponentLe_iff]
  intro d hd
  classical
  rw [MvPolynomial.coeff_C] at hd
  split_ifs at hd with h
  · subst h; simp
  · exact absurd rfl hd

private lemma hasX0ExponentLt_X_of_ne_zero {R : Type*} [CommSemiring R] {j m : ℕ}
    (hj : j ≠ 0) (hm : 0 < m) : hasX0ExponentLt (X j : MvPolynomial ℕ R) m := by
  rw [hasX0ExponentLt_iff]
  intro d hd
  classical
  rw [MvPolynomial.coeff_X] at hd
  split_ifs at hd with h
  · subst h; simpa [Finsupp.single_eq_of_ne (Ne.symm hj)]
  · exact absurd rfl hd

private lemma hasX0ExponentLe.prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ R) (m : ι → ℕ)
    (hf : ∀ i ∈ s, hasX0ExponentLe (f i) (m i)) :
    hasX0ExponentLe (∏ i ∈ s, f i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasX0ExponentLe_C (1 : R) 0
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasX0ExponentLe.pow {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {m : ℕ}
    (hp : hasX0ExponentLe p m) (k : ℕ) : hasX0ExponentLe (p ^ k) (k * m) := by
  induction k with
  | zero => simpa using hasX0ExponentLe_C (1 : R) 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hp

private lemma hasX0ExponentLe_X_mul_pderiv_zero_sub {R : Type*} [CommRing R]
    {p : MvPolynomial ℕ R} {m : ℕ} (hp : hasX0ExponentLt p m) (r : R) :
    hasX0ExponentLt (X 0 * pderiv 0 p - r • p) m := by
  rw [hasX0ExponentLt_iff]
  intro d hd
  classical
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_smul,
    smul_eq_mul] at hd
  by_cases hd0 : d 0 = 0
  · by_contra! hm0
    have h0 : p.coeff d = 0 := by
      by_contra hne
      exact absurd ((hasX0ExponentLt_iff p m).mp hp hne) (by omega)
    have hns : 0 ∉ d.support := by simp [hd0]
    simp [hns, h0] at hd
  · have hs : 0 ∈ d.support := Finsupp.mem_support_iff.mpr hd0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), MvPolynomial.coeff_pderiv,
      Finsupp.sub_add_single_one_cancel hd0] at hd
    by_contra! hm0
    have h0 : p.coeff d = 0 := by
      by_contra hne
      exact absurd ((hasX0ExponentLt_iff p m).mp hp hne) (by omega)
    simp [h0] at hd

private lemma hasX0ExponentLt.X_mul_of_ne_zero {R : Type*} [CommRing R] {j m : ℕ}
    {p : MvPolynomial ℕ R} (hj : j ≠ 0) (hp : hasX0ExponentLt p m) :
    hasX0ExponentLt (X j * p) m := by
  rw [hasX0ExponentLt_iff]
  intro d hd
  classical
  rw [MvPolynomial.coeff_X_mul'] at hd
  by_cases hjs : j ∈ d.support
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjs h)] at hd
    simpa [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (Ne.symm hj)] using
      (hasX0ExponentLt_iff p m).mp hp hd
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjs)] at hd
    exact absurd rfl hd

private lemma hasX0ExponentLt.pderiv_of_ne_zero {R : Type*} [CommRing R] {j m : ℕ}
    {p : MvPolynomial ℕ R} (hj : j ≠ 0) (hp : hasX0ExponentLt p m) :
    hasX0ExponentLt (pderiv j p) m := by
  rw [hasX0ExponentLt_iff]
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hj)] using
    (hasX0ExponentLt_iff p m).mp hp (left_ne_zero_of_mul hd)

private lemma hasX0ExponentLe_X_zero_mul {R : Type*} [CommRing R] {p : MvPolynomial ℕ R} {m : ℕ}
    (hp : hasX0ExponentLt p m) : hasX0ExponentLe (X 0 * p) m := by
  rw [hasX0ExponentLe_iff]
  intro d hd
  classical
  rw [MvPolynomial.coeff_X_mul'] at hd
  by_cases h0s : 0 ∈ d.support
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0s h)] at hd
    have hlt := (hasX0ExponentLt_iff p m).mp hp hd
    rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hlt
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0s)] at hd
    exact absurd rfl hd

/-- Joint `X_0`-exponent bounds for `Q_n` (`prop:HJpoly`, part 2) and `D(2n-1) Q_n` (`rem:Dn`). -/
theorem hasX0ExponentLt_hjPoly_and_le_opD (n : ℕ) :
    (1 ≤ n → hasX0ExponentLt (hjPoly n) n) ∧
      hasX0ExponentLe (opD ℚ (2 * (n : ℤ) - 1) (hjPoly n)) n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  have hlt : 1 ≤ n → hasX0ExponentLt (hjPoly n) n := fun hn ↦ by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        rw [hjPoly_one, sq]
        have h1 := hasX0ExponentLt_X_of_ne_zero (R := ℚ) one_ne_zero Nat.zero_lt_one
        have h0 : hasX0ExponentLe (X 1 : MvPolynomial ℕ ℚ) 0 := by
          rw [hasX0ExponentLe_iff]
          intro d hd
          simpa using Nat.lt_one_iff.mp ((hasX0ExponentLt_iff _ _).mp h1 hd)
        simpa using (hasX0ExponentLt.mul_lt h0 h1).C_mul _
      | succ k =>
        rw [hjPoly_succ]
        refine hasX0ExponentLt.sum _ _ fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        refine (hasX0ExponentLt.sum _ _ fun s hs ↦ ?_).C_mul _
        have hle := hasX0ExponentLe.prod Finset.univ
          (fun i : Fin (2 * j) ↦ opD ℚ (2 * (s i : ℤ) - 1) (hjPoly (s i))) s
          fun i _ ↦ (ih (s i) (by have := compTuples_apply_le hs i; omega)).2
        have hsum : ∑ i : Fin (2 * j), s i = k + 2 - j := mem_compTuples_iff.mp hs
        rw [hasX0ExponentLt_iff]
        intro d hd
        have := (hasX0ExponentLe_iff _ _).mp hle hd
        omega
  refine ⟨hlt, ?_⟩
  cases n with
  | zero =>
    have h0 : opD ℚ (2 * ((0 : ℕ) : ℤ) - 1) (hjPoly 0) = X 1 := by
      rw [hjPoly_zero, opD_apply, show (1 : MvPolynomial ℕ ℚ) = C 1 from rfl, jetDeriv_C,
        mul_zero, zero_sub, C_1, mul_one]
      norm_num
    rw [h0, hasX0ExponentLe_iff]
    intro d hd
    classical
    rw [MvPolynomial.coeff_X] at hd
    split_ifs at hd with heq
    · subst heq; simp
    · exact absurd rfl hd
  | succ m =>
    have hm_lt := hlt (Nat.succ_pos m)
    rw [opD_hjPoly_eq (m + 1)]
    refine hasX0ExponentLe.add ?_ ?_
    · exact ((hasX0ExponentLe_X_mul_pderiv_zero_sub hm_lt _).X_mul_of_ne_zero one_ne_zero).le
    · refine hasX0ExponentLe_X_zero_mul (hasX0ExponentLt.sum _ _ fun j hj ↦ ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact (hm_lt.pderiv_of_ne_zero (by omega)).X_mul_of_ne_zero (by omega)

/-- Strict `X_0`-exponent bound on `Q_n` for `n ≥ 1` (`prop:HJpoly`, part 2). -/
theorem hasX0ExponentLt_hjPoly {n : ℕ} (hn : 1 ≤ n) : hasX0ExponentLt (hjPoly n) n :=
  (hasX0ExponentLt_hjPoly_and_le_opD n).1 hn

/-- Non-strict `X_0`-exponent bound on `D(2s - 1) Q_s` (`rem:Dn`). -/
theorem hasX0ExponentLe_opD_hjPoly (s : ℕ) :
    hasX0ExponentLe (opD ℚ (2 * (s : ℤ) - 1) (hjPoly s)) s :=
  (hasX0ExponentLt_hjPoly_and_le_opD s).2

/-- Admissible exponent conditions for every monomial in `Q_n` (`rem:admissibleQ`,
`\eqref{kconds}`). -/
theorem mem_support_hjPoly_conditions {n : ℕ} (hn : 1 ≤ n) {d : ℕ →₀ ℕ}
    (hd : d ∈ (hjPoly n).support) :
    (∑ j ∈ Finset.range (n + 1), d j = 2 * n) ∧
      (∑ j ∈ Finset.range (n + 1), j * d j = 2 * n) ∧
      d 0 < n ∧ n < ∑ j ∈ Finset.Icc 1 n, d j := by
  have hd_coeff : (hjPoly n).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hvars : d.support ⊆ Finset.range (n + 1) := fun j hj ↦
    (hasVarsLe_hjPoly n).vars_subset_range
      ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)
  have hbi := (isBihomogeneous_iff (hjPoly n) (2 * n) (2 * n)).mp (isBihomogeneous_hjPoly n)
  have hdeg : ∑ j ∈ Finset.range (n + 1), d j = 2 * n := by
    have hw := hbi.1 hd_coeff
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    simp_rw [jetDegWeight_apply, smul_eq_mul, mul_one] at hw
    rw [← hw]
    exact (Finset.sum_subset hvars fun j _ hj_not ↦
      Finsupp.notMem_support_iff.mp hj_not).symm
  have hord : ∑ j ∈ Finset.range (n + 1), j * d j = 2 * n := by
    have hw := hbi.2 hd_coeff
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    simp_rw [jetOrdWeight_apply, smul_eq_mul, mul_comm (d _)] at hw
    rw [← hw]
    exact (Finset.sum_subset hvars fun j _ hj_not ↦ by
      simp [Finsupp.notMem_support_iff.mp hj_not]).symm
  have hlt0 : d 0 < n := (hasX0ExponentLt_iff _ _).mp (hasX0ExponentLt_hjPoly hn) hd_coeff
  have hsum_split : d 0 + ∑ j ∈ Finset.Icc 1 n, d j = 2 * n := by
    rw [← hdeg, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
  exact ⟨hdeg, hord, hlt0, by omega⟩

/-- Weighted bihomogeneity of `f_n` of bidegree `(1, 2n)` (`cor:f`). -/
theorem fRatFn_bihomogeneous (M₀ : ℝ) (n : ℕ) {c : ℝ} (hc : c ≠ 0) (κ : ℝ) (w : ℕ → ℝ) :
    fRatFn M₀ n (fun j ↦ c * κ ^ j * w j) = c * κ ^ (2 * n) * fRatFn M₀ n w := by
  rw [fRatFn_def, fRatFn_def]
  have hbi : IsBihomogeneous (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) (2 * n) (2 * n) :=
    (isBihomogeneous_hjPoly n).map (algebraMap ℚ ℝ)
  rw [eval_bihomogeneous_scale hbi c κ w]
  have h0 : c * κ ^ 0 * w 0 = c * w 0 := by simp
  rw [h0, mul_zpow]
  have hpow : c ^ (2 * n) / c ^ ((2 : ℤ) * n - 1) = c := by
    rw [← zpow_natCast c (2 * n), ← zpow_sub₀ hc]
    have hexp : ((2 * n : ℕ) : ℤ) - ((2 : ℤ) * n - 1) = 1 := by omega
    rw [hexp, zpow_one]
  calc M₀ ^ (2 * n) * (c ^ (2 * n) * κ ^ (2 * n) *
          MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) /
          (c ^ ((2 : ℤ) * n - 1) * w 0 ^ ((2 : ℤ) * n - 1)))
      = M₀ ^ (2 * n) * ((c ^ (2 * n) / c ^ ((2 : ℤ) * n - 1)) * κ ^ (2 * n) *
          (MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) /
            w 0 ^ ((2 : ℤ) * n - 1))) := by ring
    _ = c * κ ^ (2 * n) * (M₀ ^ (2 * n) *
          (MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) /
            w 0 ^ ((2 : ℤ) * n - 1))) := by rw [hpow]; ring

/-! ### 3. Higher derivatives of `√(2Φ)`, `R_n`, and `g_n` -/

/-- Closed formula for the `l`-th derivative of `Real.sqrt` on `(0, ∞)`. -/
theorem iteratedDeriv_real_sqrt (l : ℕ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv l Real.sqrt y = (l ! : ℝ) * (binomHalf l : ℝ) * Real.sqrt y / y ^ l := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
    have hev : iteratedDeriv l Real.sqrt =ᶠ[𝓝 y]
        fun z ↦ (l ! : ℝ) * (binomHalf l : ℝ) * Real.sqrt z / z ^ l := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiv_d := ((Real.hasDerivAt_sqrt hy.ne').const_mul ((l ! : ℝ) * (binomHalf l : ℝ))).div
      (hasDerivAt_pow l y) (pow_ne_zero l hy.ne')
    have heq_f : (fun z ↦ (l ! : ℝ) * (binomHalf l : ℝ) * Real.sqrt z / z ^ l) =
        (fun z ↦ (l ! : ℝ) * (binomHalf l : ℝ) * Real.sqrt z) / (fun z ↦ z ^ l) := by
      ext z; simp [mul_assoc]
    rw [heq_f, hdiv_d.deriv, binomHalf_succ, Nat.factorial_succ]
    push_cast
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
    have hpow_sub : (l : ℝ) * y ^ (l - 1) * y = (l : ℝ) * y ^ l := by
      cases l with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ']; ring
    have hpow_ne : y ^ l ≠ 0 := pow_ne_zero l hy.ne'
    have hsqrt_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hl1_ne : (l : ℝ) + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff (pow_ne_zero 2 hpow_ne) (pow_ne_zero (l + 1) hy.ne')]
    have hmul_lhs :
        ((l ! : ℝ) * (binomHalf l : ℝ) * (1 / (2 * Real.sqrt y)) * y ^ l -
          (l ! : ℝ) * (binomHalf l : ℝ) * Real.sqrt y * ((l : ℝ) * y ^ (l - 1))) *
            y ^ (l + 1) =
          (l ! : ℝ) * (binomHalf l : ℝ) * (1 / 2 - (l : ℝ)) * Real.sqrt y * (y ^ l) ^ 2 := by
      have h1 : (1 / (2 * Real.sqrt y)) * y ^ l * y ^ (l + 1) =
          1 / 2 * Real.sqrt y * (y ^ l) ^ 2 := by
        rw [pow_succ]
        field_simp
        rw [Real.sq_sqrt hy.le]
      have h2 : Real.sqrt y * ((l : ℝ) * y ^ (l - 1)) * y ^ (l + 1) =
          (l : ℝ) * Real.sqrt y * (y ^ l) ^ 2 := by
        rw [pow_succ]
        calc Real.sqrt y * ((l : ℝ) * y ^ (l - 1)) * (y ^ l * y)
            = ((l : ℝ) * y ^ (l - 1) * y) * Real.sqrt y * y ^ l := by ring
          _ = ((l : ℝ) * y ^ l) * Real.sqrt y * y ^ l := by rw [hpow_sub]
          _ = (l : ℝ) * Real.sqrt y * (y ^ l) ^ 2 := by ring
      calc ((l ! : ℝ) * (binomHalf l : ℝ) * (1 / (2 * Real.sqrt y)) * y ^ l -
              (l ! : ℝ) * (binomHalf l : ℝ) * Real.sqrt y * ((l : ℝ) * y ^ (l - 1))) *
                y ^ (l + 1)
          = (l ! : ℝ) * (binomHalf l : ℝ) *
              ((1 / (2 * Real.sqrt y)) * y ^ l * y ^ (l + 1)) -
              (l ! : ℝ) * (binomHalf l : ℝ) *
                (Real.sqrt y * ((l : ℝ) * y ^ (l - 1)) * y ^ (l + 1)) := by ring
        _ = (l ! : ℝ) * (binomHalf l : ℝ) * (1 / 2 - (l : ℝ)) * Real.sqrt y * (y ^ l) ^ 2 := by
              rw [h1, h2]; ring
    rw [hmul_lhs]
    field_simp

private lemma card_fin_fun_profile_mul_prod_factorial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l : ℕ) (w : α → ℕ), ∑ a, w a = l →
      ((Finset.univ : Finset (Fin l → α)).filter
          (fun k ↦ ∀ a, (Finset.univ.filter fun i ↦ k i = a).card = w a)).card *
        ∏ a, (w a)! = l ! := by
  intro l
  induction l with
  | zero =>
    intro w hw
    have hw0 : ∀ a, w a = 0 := fun a ↦ by
      have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (w x)) (Finset.mem_univ a)
      omega
    have huniv : ((Finset.univ : Finset (Fin 0 → α)).filter
        (fun k ↦ ∀ a, (Finset.univ.filter fun i ↦ k i = a).card = w a)) = Finset.univ := by
      ext k; simp [hw0]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_mul,
      Finset.prod_eq_one (fun a _ ↦ by simp [hw0 a]), Nat.factorial_zero]
  | succ l ih =>
    intro w hw
    let S := (Finset.univ : Finset (Fin (l + 1) → α)).filter
      (fun k ↦ ∀ a, (Finset.univ.filter fun i ↦ k i = a).card = w a)
    have hcard_S : S.card = ∑ a₀ : α, (S.filter fun k ↦ k 0 = a₀).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := S) (g := fun k ↦ k 0)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ 1)]
      simp only [Finset.card_eq_sum_ones]
    have hterm : ∀ a₀ : α, (S.filter fun k ↦ k 0 = a₀).card * ∏ a, (w a)! = w a₀ * l ! := by
      intro a₀
      by_cases hwa : w a₀ = 0
      · have hemp : S.filter (fun k ↦ k 0 = a₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k hk h0
          have hmem := (Finset.mem_filter.mp hk).2 a₀
          have hpos : 0 < (Finset.univ.filter fun i : Fin (l + 1) ↦ k i = a₀).card :=
            Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          omega
        rw [hemp, Finset.card_empty, zero_mul, hwa, zero_mul]
      · let w' : α → ℕ := Function.update w a₀ (w a₀ - 1)
        have hsum_w' : ∑ a, w' a = l := by
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₀)
          have hadd' := Finset.add_sum_erase Finset.univ w' (Finset.mem_univ a₀)
          have heq : ∑ a ∈ Finset.univ.erase a₀, w' a = ∑ a ∈ Finset.univ.erase a₀, w a :=
            Finset.sum_congr rfl fun a ha ↦ Function.update_of_ne (Finset.ne_of_mem_erase ha) _ _
          have hw'0 : w' a₀ = w a₀ - 1 := Function.update_self _ _ _
          omega
        let S' := (Finset.univ : Finset (Fin l → α)).filter
          (fun k' ↦ ∀ a, (Finset.univ.filter fun i ↦ k' i = a).card = w' a)
        have hbij : (S.filter fun k ↦ k 0 = a₀).card = S'.card := by
          refine Finset.card_bij (fun k _ ↦ Fin.tail k) ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_filter] at hk ⊢
            refine ⟨Finset.mem_univ _, fun a ↦ ?_⟩
            have hcnt : (Finset.univ.filter fun i : Fin (l + 1) ↦ k i = a).card =
                (if k 0 = a then 1 else 0) +
                  (Finset.univ.filter fun i : Fin l ↦ Fin.tail k i = a).card := by
              simp only [Finset.card_filter, Fin.sum_univ_succ]; rfl
            have hka := (Finset.mem_filter.mp hk.1).2 a
            by_cases ha : a = a₀
            · subst ha
              simp only [hk.2, ↓reduceIte] at hcnt
              simp only [w', Function.update_self]; omega
            · have hne : k 0 ≠ a := by rw [hk.2]; exact Ne.symm ha
              simp only [hne, ↓reduceIte, zero_add] at hcnt
              simp only [w', Function.update_of_ne ha]; omega
          · intro k₁ hk₁ k₂ hk₂ htail
            rw [← Fin.cons_self_tail k₁, ← Fin.cons_self_tail k₂,
              (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2, htail]
          · intro k' hk'
            refine ⟨Fin.cons a₀ k', ?_, by simp⟩
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, fun a ↦ ?_⟩, by simp⟩
            have hcnt : (Finset.univ.filter fun i : Fin (l + 1) ↦
                  (Fin.cons a₀ k' : Fin (l + 1) → α) i = a).card =
                (if a₀ = a then 1 else 0) +
                  (Finset.univ.filter fun i : Fin l ↦ k' i = a).card := by
              simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            have hk'a := (Finset.mem_filter.mp hk').2 a
            by_cases ha : a = a₀
            · subst ha
              simp only [↓reduceIte, w', Function.update_self] at hcnt hk'a; omega
            · have hne : a₀ ≠ a := Ne.symm ha
              simp only [hne, ↓reduceIte, zero_add, w', Function.update_of_ne ha] at hcnt hk'a
              omega
        have hprod_w : ∏ a, (w a)! = w a₀ * ∏ a, (w' a)! := by
          rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ (w a)!) (Finset.mem_univ a₀),
            ← Finset.mul_prod_erase Finset.univ (fun a ↦ (w' a)!) (Finset.mem_univ a₀)]
          have heq : ∏ a ∈ Finset.univ.erase a₀, (w' a)! = ∏ a ∈ Finset.univ.erase a₀, (w a)! :=
            Finset.prod_congr rfl fun a ha ↦ by
              dsimp only [w']
              rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
          have hfac : (w a₀)! = w a₀ * (w' a₀)! := by
            simp only [w', Function.update_self]
            cases hwa0 : w a₀ with
            | zero => contradiction
            | succ m => simp [Nat.factorial_succ]
          rw [heq, hfac, mul_assoc]
        rw [hbij, hprod_w, mul_left_comm, ih w' hsum_w']
    rw [hcard_S, Finset.sum_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hw, Nat.factorial_succ]

private def partMultK {n l : ℕ} (k : Fin l → ℕ) (j : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin l ↦ k i = (j : ℕ)).card

private lemma partMultK_mem_faaDiBruno {n l : ℕ} {k : Fin l → ℕ}
    (hk : k ∈ compPosTuples l n) :
    partMultK (n := n) k ∈ Analysis.faaDiBrunoPartitions n ∧
      Analysis.faaDiBrunoOrder n (partMultK (n := n) k) = l := by
  have hk' := mem_compPosTuples_iff.mp hk
  have hki_le : ∀ i : Fin l, k i ≤ n := fun i ↦ by
    calc k i ≤ ∑ t, k t := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = n := hk'.2
  have h0 : partMultK (n := n) k 0 = 0 := by
    change (Finset.univ.filter fun i : Fin l ↦ k i = 0).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have := hk'.1 i
    omega
  let toIcc : Fin l → {x : ℕ // x ∈ Finset.Icc 1 n} := fun i ↦
    ⟨k i, Finset.mem_Icc.mpr ⟨hk'.1 i, hki_le i⟩⟩
  have hfilt : ∀ y : {x : ℕ // x ∈ Finset.Icc 1 n},
      Finset.univ.filter (fun i : Fin l ↦ toIcc i = y) =
        Finset.univ.filter (fun i : Fin l ↦ k i = y.1) := fun y ↦ by
    ext i; simp [toIcc, Subtype.ext_iff]
  have hsum_k : ∑ y ∈ (Finset.Icc 1 n).attach,
      y.1 * partMultK (n := n) k ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = n := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin l)))
      (g := toIcc) (t := (Finset.Icc 1 n).attach) (fun _ _ ↦ Finset.mem_attach _ _) k
    calc ∑ y ∈ (Finset.Icc 1 n).attach,
          y.1 * partMultK (n := n) k ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
        = ∑ y ∈ (Finset.Icc 1 n).attach,
            ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ toIcc i = y), k i := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hfilt y, Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
            Finset.sum_const, smul_eq_mul, mul_comm]
          rfl
      _ = ∑ i : Fin l, k i := hfib
      _ = n := hk'.2
  have hord_k : Analysis.faaDiBrunoOrder n (partMultK (n := n) k) = l := by
    rw [Analysis.faaDiBrunoOrder_def]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin l)))
      (g := toIcc) (t := (Finset.Icc 1 n).attach) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ : Fin l ↦ 1)
    calc ∑ y ∈ (Finset.Icc 1 n).attach,
          partMultK (n := n) k ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
        = ∑ y ∈ (Finset.Icc 1 n).attach,
            ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ toIcc i = y), 1 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hfilt y]
          change (Finset.univ.filter fun i : Fin l ↦ k i = y.1).card = _
          rw [Finset.card_eq_sum_ones]
      _ = ∑ _ : Fin l, 1 := hfib
      _ = l := by simp
  exact ⟨Analysis.mem_faaDiBrunoPartitions_iff.mpr ⟨h0, hsum_k⟩, hord_k⟩

private lemma prod_partMultK {n l : ℕ} {k : Fin l → ℕ} (hk : k ∈ compPosTuples l n)
    (g : ℕ → ℝ) :
    (∏ i : Fin l, g (k i)) =
      ∏ y ∈ (Finset.Icc 1 n).attach,
        (g y.1) ^ (partMultK (n := n) k ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
  have hk' := mem_compPosTuples_iff.mp hk
  have hki_le : ∀ i : Fin l, k i ≤ n := fun i ↦ by
    calc k i ≤ ∑ t, k t := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = n := hk'.2
  let toIcc : Fin l → {x : ℕ // x ∈ Finset.Icc 1 n} := fun i ↦
    ⟨k i, Finset.mem_Icc.mpr ⟨hk'.1 i, hki_le i⟩⟩
  have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin l)))
    (g := toIcc) (t := (Finset.Icc 1 n).attach) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun i ↦ g (k i))
  rw [← hfib]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  have hfilt : Finset.univ.filter (fun i : Fin l ↦ toIcc i = y) =
      Finset.univ.filter (fun i : Fin l ↦ k i = y.1) := by
    ext i; simp [toIcc, Subtype.ext_iff]
  rw [hfilt, Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.prod_const]
  rfl

private lemma card_compPosTuples_fiber {n l : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ Analysis.faaDiBrunoPartitions n)
    (hl : Analysis.faaDiBrunoOrder n ℓ = l) :
    ((compPosTuples l n).filter fun k ↦ partMultK (n := n) k = ℓ).card *
      (∏ y ∈ (Finset.Icc 1 n).attach,
        (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)!) = l ! := by
  have hmem := Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ
  have hsum_ℓ : ∑ j : Fin (n + 1), ℓ j = l := by
    rw [← hl, Analysis.faaDiBrunoOrder_def]
    rw [← Finset.add_sum_erase Finset.univ ℓ (Finset.mem_univ (0 : Fin (n + 1))), hmem.1,
      zero_add]
    refine Finset.sum_bij
      (fun j hj ↦ ⟨(j : ℕ), Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)),
          Nat.lt_succ_iff.mp j.2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg Subtype.val h))
      (fun y _ ↦ ⟨⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩,
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by
          have := (Finset.mem_Icc.mp y.2).1; simp; omega), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hprod_ℓ : ∏ y ∈ (Finset.Icc 1 n).attach,
      (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)! = ∏ j : Fin (n + 1), (ℓ j)! := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (ℓ j)!) (Finset.mem_univ (0 : Fin (n + 1))),
      hmem.1, Nat.factorial_zero, one_mul]
    refine Finset.prod_bij
      (fun y _ ↦ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)
      (fun y _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by
        have := (Finset.mem_Icc.mp y.2).1; simp; omega), Finset.mem_univ _⟩)
      (fun y₁ _ y₂ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨(j : ℕ), Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)),
          Nat.lt_succ_iff.mp j.2⟩⟩, Finset.mem_attach _ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hbij : ((compPosTuples l n).filter fun k ↦ partMultK (n := n) k = ℓ).card =
      ((Finset.univ : Finset (Fin l → Fin (n + 1))).filter
        (fun k ↦ ∀ j, (Finset.univ.filter fun i ↦ k i = j).card = ℓ j)).card := by
    refine Finset.card_bij
      (fun k hk i ↦ ⟨k i, Nat.lt_succ_of_le (by
        have hk' := mem_compPosTuples_iff.mp (Finset.mem_filter.mp hk).1
        calc k i ≤ ∑ t, k t := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          _ = n := hk'.2)⟩)
      (fun k hk ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
        rw [← congrFun (Finset.mem_filter.mp hk).2 j]
        simp only [partMultK, Fin.ext_iff])
      (fun k₁ _ k₂ _ h ↦ funext fun i ↦ congrArg Fin.val (congrFun h i))
      (fun k hk ↦ by
        have hkw := (Finset.mem_filter.mp hk).2
        have hk_pos : ∀ i : Fin l, 1 ≤ (k i : ℕ) := fun i ↦ by
          by_contra! h0
          have hki0 : k i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          have hpos : 0 < (Finset.univ.filter fun t ↦ k t = (0 : Fin (n + 1))).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki0⟩⟩
          have := hkw 0
          omega
        have hk_sum : ∑ i : Fin l, (k i : ℕ) = n := by
          have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin l)))
            (g := k) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ (k i : ℕ))
          rw [← hfib]
          have hlhs : ∑ j : Fin (n + 1),
              ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ k i = j), (k i : ℕ) =
              ∑ j : Fin (n + 1), (j : ℕ) * ℓ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
              Finset.sum_const, smul_eq_mul, mul_comm, hkw j]
          rw [hlhs, ← Finset.add_sum_erase Finset.univ
            (fun j : Fin (n + 1) ↦ (j : ℕ) * ℓ j) (Finset.mem_univ (0 : Fin (n + 1))),
            Fin.val_zero, zero_mul, zero_add]
          calc ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (j : ℕ) * ℓ j
              = ∑ x ∈ (Finset.Icc 1 n).attach,
                  x.1 * ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ := by
                refine Finset.sum_bij
                  (fun j hj ↦ ⟨(j : ℕ), Finset.mem_Icc.mpr
                    ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)),
                      Nat.lt_succ_iff.mp j.2⟩⟩)
                  (fun _ _ ↦ Finset.mem_attach _ _)
                  (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg Subtype.val h))
                  (fun y _ ↦ ⟨⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩,
                    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by
                      have := (Finset.mem_Icc.mp y.2).1; simp; omega), Finset.mem_univ _⟩, rfl⟩)
                  (fun _ _ ↦ rfl)
            _ = n := hmem.2
        refine ⟨fun i ↦ (k i : ℕ), Finset.mem_filter.mpr
          ⟨mem_compPosTuples_iff.mpr ⟨hk_pos, hk_sum⟩, funext fun j ↦ ?_⟩, funext fun _ ↦ rfl⟩
        rw [← hkw j]
        simp only [partMultK, Fin.ext_iff])
  rw [hbij, hprod_ℓ]
  convert card_fin_fun_profile_mul_prod_factorial l ℓ hsum_ℓ

private lemma contDiff_bump_mul_sqrt {y₀ : ℝ} (b : ContDiffBump y₀) (hb : b.rOut < y₀) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ b y * Real.sqrt y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases le_or_gt y 0 with hy | hy
  · have hzero : (fun z ↦ b z * Real.sqrt z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (show y < y₀ - b.rOut by linarith)] with z hz
      have hz' : z < y₀ - b.rOut := hz
      have hneg : z - y₀ < 0 := by have := lt_trans b.rIn_pos b.rIn_lt_rOut; linarith
      have hdist : b.rOut ≤ dist z y₀ := by
        rw [Real.dist_eq, abs_of_neg hneg]; linarith
      rw [b.zero_of_le_dist hdist, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · exact b.contDiffAt.mul (Real.contDiffAt_sqrt hy.ne')

/-- Higher derivatives of `√Φ` (`lemma:DerSqrtPhi`). -/
theorem lemma_DerSqrtPhi {n : ℕ} (hn : 1 ≤ n) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hpos : ∀ x, 0 < Φ x) (x : ℝ) :
    iteratedDeriv n (fun t ↦ Real.sqrt (Φ t)) x =
      Real.sqrt (Φ x) *
        ∑ l ∈ Finset.Icc 1 n,
          ∑ k ∈ compPosTuples l n,
            (binomHalf l : ℝ) * ((n ! : ℝ) / ∏ i : Fin l, ((k i)! : ℝ)) *
              (∏ i : Fin l, iteratedDeriv (k i) Φ x) / Φ x ^ l := by
  classical
  let b : ContDiffBump (Φ x) :=
    ⟨Φ x / 3, Φ x / 2, by positivity [hpos x], by linarith [hpos x]⟩
  let h : ℝ → ℝ := fun y ↦ b y * Real.sqrt y
  have hc_h : ContDiff ℝ ∞ h := contDiff_bump_mul_sqrt b (by dsimp [b]; linarith [hpos x])
  have hh_ev : h =ᶠ[𝓝 (Φ x)] Real.sqrt := by
    filter_upwards [b.eventuallyEq_one] with y hy; simp [h, hy]
  have hcomp_ev : (h ∘ Φ) =ᶠ[𝓝 x] (fun t ↦ Real.sqrt (Φ t)) :=
    hh_ev.comp_tendsto hΦ.continuous.continuousAt
  have hh_der : ∀ l : ℕ, iteratedDeriv l h (Φ x) = iteratedDeriv l Real.sqrt (Φ x) := fun l ↦
    hh_ev.iteratedDeriv_eq l
  rw [hcomp_ev.symm.iteratedDeriv_eq n,
    Analysis.iteratedDeriv_comp_eq_faaDiBruno (hc_h.of_le (by simp)) (hΦ.of_le (by simp)) x]
  simp_rw [hh_der]
  have hrhs_fib :
      (∑ l ∈ Finset.Icc 1 n,
          ∑ k ∈ compPosTuples l n,
            (binomHalf l : ℝ) * ((n ! : ℝ) / ∏ i : Fin l, ((k i)! : ℝ)) *
              (∏ i : Fin l, iteratedDeriv (k i) Φ x) / Φ x ^ l) =
        ∑ l ∈ Finset.Icc 1 n,
          ∑ ℓ ∈ (Analysis.faaDiBrunoPartitions n).filter
              (fun ℓ ↦ Analysis.faaDiBrunoOrder n ℓ = l),
            ∑ k ∈ (compPosTuples l n).filter (fun k ↦ partMultK (n := n) k = ℓ),
              (binomHalf l : ℝ) * ((n ! : ℝ) / ∏ i : Fin l, ((k i)! : ℝ)) *
                (∏ i : Fin l, iteratedDeriv (k i) Φ x) / Φ x ^ l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (Finset.sum_fiberwise_of_maps_to (g := partMultK (n := n))
      (t := (Analysis.faaDiBrunoPartitions n).filter (fun ℓ ↦ Analysis.faaDiBrunoOrder n ℓ = l))
      (fun k hk ↦ Finset.mem_filter.mpr (partMultK_mem_faaDiBruno hk)) _).symm
  have hlhs_fib :
      (∑ ℓ ∈ Analysis.faaDiBrunoPartitions n,
          (Analysis.faaDiBrunoCoeff n ℓ : ℝ) *
            iteratedDeriv (Analysis.faaDiBrunoOrder n ℓ) Real.sqrt (Φ x) *
            ∏ y ∈ (Finset.Icc 1 n).attach,
              (iteratedDeriv y.1 Φ x) ^
                (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)) =
        ∑ l ∈ Finset.Icc 1 n,
          ∑ ℓ ∈ (Analysis.faaDiBrunoPartitions n).filter
              (fun ℓ ↦ Analysis.faaDiBrunoOrder n ℓ = l),
            (Analysis.faaDiBrunoCoeff n ℓ : ℝ) *
              iteratedDeriv l Real.sqrt (Φ x) *
              ∏ y ∈ (Finset.Icc 1 n).attach,
                (iteratedDeriv y.1 Φ x) ^
                  (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Analysis.faaDiBrunoOrder n)
      (t := Finset.Icc 1 n) (fun ℓ hℓ ↦ ?_)]
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [(Finset.mem_filter.mp hℓ).2]
    · have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
      rw [Finset.mem_Icc, Analysis.faaDiBrunoOrder_def]
      constructor
      · by_contra! h0
        have hle0 : ∑ x ∈ (Finset.Icc 1 n).attach,
            ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ = 0 := by omega
        rw [Finset.sum_eq_zero_iff] at hle0
        have hzero : ∑ x ∈ (Finset.Icc 1 n).attach,
            x.1 * ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by rw [hle0 y hy, mul_zero]
        omega
      · calc ∑ x ∈ (Finset.Icc 1 n).attach,
              ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩
            ≤ ∑ x ∈ (Finset.Icc 1 n).attach,
                x.1 * ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              have hy1 := (Finset.mem_Icc.mp y.2).1
              calc ℓ _ = 1 * ℓ _ := (one_mul _).symm
                _ ≤ y.1 * ℓ _ := Nat.mul_le_mul_right _ hy1
          _ = n := hsum
  rw [hlhs_fib, hrhs_fib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓf ↦ ?_
  obtain ⟨hℓ, hord⟩ := Finset.mem_filter.mp hℓf
  have hfib_card := card_compPosTuples_fiber hℓ hord
  have hdvd : Analysis.faaDiBrunoDenom n ℓ ∣ n ! := Analysis.faaDiBrunoDenom_dvd_factorial hℓ
  have hcoeff_real : (Analysis.faaDiBrunoCoeff n ℓ : ℝ) =
      (n ! : ℝ) / (∏ y ∈ (Finset.Icc 1 n).attach,
        ((ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)! : ℝ) *
          ((y.1)! : ℝ) ^ (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)) := by
    rw [Analysis.faaDiBrunoCoeff_def, Nat.cast_div hdvd (by
      rw [Analysis.faaDiBrunoDenom_def]
      push_cast
      exact Finset.prod_ne_zero_iff.mpr fun y _ ↦
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))),
      Analysis.faaDiBrunoDenom_def]
    push_cast
    rfl
  have hterm_k : ∀ k ∈ (compPosTuples l n).filter (fun k ↦ partMultK (n := n) k = ℓ),
      (binomHalf l : ℝ) * ((n ! : ℝ) / ∏ i : Fin l, ((k i)! : ℝ)) *
          (∏ i : Fin l, iteratedDeriv (k i) Φ x) / Φ x ^ l =
        (binomHalf l : ℝ) * ((n ! : ℝ) / ∏ y ∈ (Finset.Icc 1 n).attach,
            ((y.1)! : ℝ) ^ (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)) *
          (∏ y ∈ (Finset.Icc 1 n).attach,
            (iteratedDeriv y.1 Φ x) ^
              (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)) / Φ x ^ l := by
    intro k hk
    obtain ⟨hk_tup, hk_mult⟩ := Finset.mem_filter.mp hk
    rw [prod_partMultK hk_tup (fun j ↦ ((j ! : ℝ))),
      prod_partMultK hk_tup (fun j ↦ iteratedDeriv j Φ x), hk_mult]
  rw [Finset.sum_congr rfl hterm_k, Finset.sum_const, nsmul_eq_mul,
    iteratedDeriv_real_sqrt l (hpos x), hcoeff_real]
  have hfib_real :
      (((compPosTuples l n).filter fun k ↦ partMultK (n := n) k = ℓ).card : ℝ) *
          (∏ y ∈ (Finset.Icc 1 n).attach,
            ((ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)! : ℝ)) =
        (l ! : ℝ) := by exact_mod_cast hfib_card
  have hprod_fac_ne :
      (∏ y ∈ (Finset.Icc 1 n).attach,
        ((ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_pow_ne :
      (∏ y ∈ (Finset.Icc 1 n).attach,
        ((y.1)! : ℝ) ^ (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hphi_ne : Φ x ^ l ≠ 0 := pow_ne_zero l (hpos x).ne'
  rw [Finset.prod_mul_distrib] at *
  field_simp
  rw [← hfib_real]
  ring

/-- Higher derivative formula `(\sqrt{2\Phi})^{(n)} = \sqrt{2\Phi} R_n(j^n(\Phi)) / \Phi^n`
(`\eqref{sqrtder}`, valid for all `n ≥ 0` by `rem:admissibleR`). -/
theorem iteratedDeriv_sqrt_two_mul (n : ℕ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hpos : ∀ x, 0 < Φ x) (x : ℝ) :
    iteratedDeriv n (fun t ↦ Real.sqrt (2 * Φ t)) x =
      Real.sqrt (2 * Φ x) * (evalJetQ (sqrtJetPoly n) Φ x / Φ x ^ n) := by
  have hmul : (fun t ↦ Real.sqrt (2 * Φ t)) = fun t ↦ Real.sqrt 2 * Real.sqrt (Φ t) := by
    ext t; exact Real.sqrt_mul zero_le_two (Φ t)
  rw [hmul, iteratedDeriv_const_mul_field, Real.sqrt_mul zero_le_two (Φ x)]
  cases n with
  | zero => simp
  | succ m =>
    rw [lemma_DerSqrtPhi (Nat.succ_pos m) hΦ hpos x, sqrtJetPoly_succ, evalJetQ_sum]
    have hphi_ne : Φ x ≠ 0 := (hpos x).ne'
    have hsum :
        (∑ l ∈ Finset.Icc 1 (m + 1),
            evalJetQ (C (binomHalf l) *
              ∑ k ∈ compPosTuples l (m + 1),
                C (((m + 1)! : ℚ) / ∏ i : Fin l, ((k i)! : ℚ)) *
                  X 0 ^ (m + 1 - l) * ∏ i : Fin l, X (k i)) Φ x) / Φ x ^ (m + 1) =
          ∑ l ∈ Finset.Icc 1 (m + 1),
            ∑ k ∈ compPosTuples l (m + 1),
              (binomHalf l : ℝ) * (((m + 1)! : ℝ) / ∏ i : Fin l, ((k i)! : ℝ)) *
                (∏ i : Fin l, iteratedDeriv (k i) Φ x) / Φ x ^ l := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l ≤ m + 1 := (Finset.mem_Icc.mp hl).2
      rw [evalJetQ_mul, evalJetQ_C, evalJetQ_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [evalJetQ_mul, evalJetQ_mul, evalJetQ_C, evalJetQ_pow, evalJetQ_X, iteratedDeriv_zero,
        evalJetQ_prod]
      simp_rw [evalJetQ_X]
      push_cast
      rw [show Φ x ^ (m + 1) = Φ x ^ (m + 1 - l) * Φ x ^ l from by
        rw [← pow_add, Nat.sub_add_cancel hlm]]
      have hne1 : Φ x ^ (m + 1 - l) ≠ 0 := pow_ne_zero _ hphi_ne
      have hne2 : Φ x ^ l ≠ 0 := pow_ne_zero _ hphi_ne
      have hne3 : (∏ i : Fin l, ((k i)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [hsum]
    ring

/-- Variable index bound `R_n ∈ ℚ[X_0, ..., X_n]`. -/
theorem hasVarsLe_sqrtJetPoly (n : ℕ) : hasVarsLe (sqrtJetPoly n) n := by
  cases n with
  | zero => rw [sqrtJetPoly_zero]; exact hasVarsLe_C 1 0
  | succ m =>
    rw [sqrtJetPoly_succ]
    refine hasVarsLe.sum _ _ fun l _ ↦ (hasVarsLe.sum _ _ fun k hk ↦ ?_).C_mul _
    refine ((hasVarsLe_C _ _).mul ?_).mul (hasVarsLe.prod _ _ fun i _ ↦ ?_)
    · clear hk
      induction (m + 1 - l) with
      | zero => simpa using hasVarsLe_C (1 : ℚ) (m + 1)
      | succ t ih => rw [pow_succ]; exact ih.mul (hasVarsLe_X (Nat.zero_le _))
    · have hk' := mem_compPosTuples_iff.mp hk
      exact hasVarsLe_X (by
        calc k i ≤ ∑ t, k t := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          _ = m + 1 := hk'.2)

/-- Bihomogeneity of `R_n` of bidegree `(n, n)` (`lemma:DerSqrtPhi`). -/
theorem isBihomogeneous_sqrtJetPoly (n : ℕ) : IsBihomogeneous (sqrtJetPoly n) n n := by
  cases n with
  | zero => rw [sqrtJetPoly_zero]; exact isBihomogeneous_one
  | succ m =>
    rw [sqrtJetPoly_succ]
    refine IsBihomogeneous.sum _ _ _ _ fun l hl ↦ ?_
    have hlm : l ≤ m + 1 := (Finset.mem_Icc.mp hl).2
    refine (IsBihomogeneous.sum _ _ _ _ fun k hk ↦ ?_).C_mul _
    have hk' := mem_compPosTuples_iff.mp hk
    have hpow : IsBihomogeneous (X 0 ^ (m + 1 - l) : MvPolynomial ℕ ℚ) (m + 1 - l) 0 := by
      simpa [mul_one, mul_zero] using (isBihomogeneous_X (R := ℚ) 0).pow (m + 1 - l)
    have hprod : IsBihomogeneous (∏ i : Fin l, (X (k i) : MvPolynomial ℕ ℚ)) l (m + 1) := by
      have hp := IsBihomogeneous.prod (Finset.univ : Finset (Fin l))
        (fun i ↦ (X (k i) : MvPolynomial ℕ ℚ)) (fun _ ↦ 1) k fun i _ ↦ isBihomogeneous_X (k i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        hk'.2] using hp
    have hmul := (hpow.C_mul (((m + 1)! : ℚ) / ∏ i : Fin l, ((k i)! : ℚ))).mul hprod
    rwa [Nat.sub_add_cancel hlm, zero_add] at hmul

/-- Strict `X_0`-exponent bound on `R_n` for `n ≥ 1` (`rem:admissibleR`). -/
theorem hasX0ExponentLt_sqrtJetPoly {n : ℕ} (hn : 1 ≤ n) : hasX0ExponentLt (sqrtJetPoly n) n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [sqrtJetPoly_succ]
    refine hasX0ExponentLt.sum _ _ fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    refine (hasX0ExponentLt.sum _ _ fun k hk ↦ ?_).C_mul _
    have hk' := mem_compPosTuples_iff.mp hk
    have hpow_le : hasX0ExponentLe (X 0 ^ (m + 1 - l) : MvPolynomial ℕ ℚ) (m + 1 - l) := by
      rw [hasX0ExponentLe_iff]
      intro d hd
      classical
      rw [MvPolynomial.coeff_X_pow] at hd
      split_ifs at hd with h
      · subst h; simp
      · exact absurd rfl hd
    have hprod_lt : hasX0ExponentLt
        (C (((m + 1)! : ℚ) / ∏ i : Fin l, ((k i)! : ℚ)) *
          ∏ i : Fin l, (X (k i) : MvPolynomial ℕ ℚ)) l := by
      refine hasX0ExponentLt.C_mul ?_ _
      have h0 : hasX0ExponentLe (∏ i : Fin l, (X (k i) : MvPolynomial ℕ ℚ)) 0 := by
        simpa using hasX0ExponentLe.prod Finset.univ
          (fun i : Fin l ↦ (X (k i) : MvPolynomial ℕ ℚ)) (fun _ ↦ 0) fun i _ ↦ by
            rw [hasX0ExponentLe_iff]
            intro d hd
            classical
            rw [MvPolynomial.coeff_X] at hd
            split_ifs at hd with h
            · subst h
              have hki : k i ≠ 0 := by have := hk'.1 i; omega
              simp [Finsupp.single_eq_of_ne (Ne.symm hki)]
            · exact absurd rfl hd
      rw [hasX0ExponentLt_iff]
      intro d hd
      have := (hasX0ExponentLe_iff _ _).mp h0 hd
      omega
    have hmul := hasX0ExponentLt.mul_lt hpow_le hprod_lt
    have heq : (C (((m + 1)! : ℚ) / ∏ i : Fin l, ((k i)! : ℚ)) *
          X 0 ^ (m + 1 - l) * ∏ i : Fin l, (X (k i) : MvPolynomial ℕ ℚ)) =
        X 0 ^ (m + 1 - l) *
          (C (((m + 1)! : ℚ) / ∏ i : Fin l, ((k i)! : ℚ)) *
            ∏ i : Fin l, (X (k i) : MvPolynomial ℕ ℚ)) := by ring
    rw [heq]
    have hlm : l ≤ m + 1 := (Finset.mem_Icc.mp hl).2
    exact hasX0ExponentLt_mono hmul (by omega)

/-- Jet representation `j^n(√(2Φ)) = √(2Φ) (g_n ∘ j^n)(Φ)` (`cor:jsqrt`, `\eqref{jg}`). -/
theorem cor_jsqrt (n : ℕ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < Φ x) (x : ℝ)
    {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (fun t ↦ Real.sqrt (2 * Φ t)) x =
      Real.sqrt (2 * Φ x) *
        gRatFn n (fun j ↦ iteratedDeriv j Φ x) ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [gRatFn_apply, gRatComp_def, iteratedDeriv_sqrt_two_mul k hΦ hpos x, evalJetQ_def,
    evalJet_def]
  simp

/-- Homogeneity of `g_n^k` of bidegree `(0, k)` (`cor:jsqrt`). -/
theorem gRatComp_bihomogeneous (k : ℕ) {c : ℝ} (hc : c ≠ 0) (κ : ℝ) (w : ℕ → ℝ) :
    gRatComp k (fun j ↦ c * κ ^ j * w j) = κ ^ k * gRatComp k w := by
  rw [gRatComp_def, gRatComp_def]
  have hbi : IsBihomogeneous (MvPolynomial.map (algebraMap ℚ ℝ) (sqrtJetPoly k)) k k :=
    (isBihomogeneous_sqrtJetPoly k).map (algebraMap ℚ ℝ)
  rw [eval_bihomogeneous_scale hbi c κ w]
  have h0 : c * κ ^ 0 * w 0 = c * w 0 := by simp
  rw [h0, mul_pow]
  have hck : c ^ k ≠ 0 := pow_ne_zero k hc
  field_simp

/-- Homogeneity of `g_n` (`cor:jsqrt`). -/
theorem gRatFn_bihomogeneous (n : ℕ) (k : Fin (n + 1)) {c : ℝ} (hc : c ≠ 0) (κ : ℝ)
    (w : ℕ → ℝ) :
    gRatFn n (fun j ↦ c * κ ^ j * w j) k = κ ^ (k : ℕ) * gRatFn n w k := by
  simp only [gRatFn_apply]
  exact gRatComp_bihomogeneous k.1 hc κ w

/-! ### 4. Structure of `S_n` (`ratJetPoly`) and `v_n` (`vRatFn`) -/

private lemma eval₂_C_eq_sum {R : Type*} [CommRing R] (g : ℕ → MvPolynomial ℕ R)
    (p : MvPolynomial ℕ R) :
    MvPolynomial.eval₂ MvPolynomial.C g p =
      ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * ∏ j ∈ d.support, g j ^ d j := by
  rw [MvPolynomial.eval₂_eq]

/-- Variable index bound `S_n ∈ ℚ[X_0, ..., X_n]`. -/
theorem hasVarsLe_ratJetPoly (n : ℕ) : hasVarsLe (ratJetPoly n) n := by
  rw [ratJetPoly_def, eval₂_C_eq_sum]
  refine hasVarsLe.sum _ _ fun d hd ↦ (hasVarsLe.prod _ _ fun j hj ↦ ?_).C_mul _
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp
    ((hasVarsLe_hjPoly n).vars_subset_range
      ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)))
  have hsqrt : hasVarsLe (sqrtJetPoly j) n := (hasVarsLe_sqrtJetPoly j).mono hjle
  clear hj
  induction (d j) with
  | zero => simpa using hasVarsLe_C (1 : ℚ) n
  | succ t ih => rw [pow_succ]; exact ih.mul hsqrt

/-- Bihomogeneity of `S_n` of bidegree `(2n, 2n)` (`prop:ExpPhi`). -/
theorem isBihomogeneous_ratJetPoly (n : ℕ) : IsBihomogeneous (ratJetPoly n) (2 * n) (2 * n) := by
  rw [ratJetPoly_def, eval₂_C_eq_sum]
  refine IsBihomogeneous.sum _ _ _ _ fun d hd ↦ ?_
  have hd_coeff : (hjPoly n).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hord := ((isBihomogeneous_iff (hjPoly n) (2 * n) (2 * n)).mp
    (isBihomogeneous_hjPoly n)).2 hd_coeff
  rw [Finsupp.weight_apply, Finsupp.sum] at hord
  have hprod := IsBihomogeneous.prod d.support (fun j ↦ sqrtJetPoly j ^ d j)
    (fun j ↦ d j * j) (fun j ↦ d j * j) fun j _ ↦ (isBihomogeneous_sqrtJetPoly j).pow (d j)
  have hsum : ∑ j ∈ d.support, d j * j = 2 * n := by
    simpa [jetOrdWeight_apply, smul_eq_mul] using hord
  rw [hsum] at hprod
  exact hprod.C_mul _

/-- Strict `X_0`-exponent bound on `S_n` for `n ≥ 1` (`prop:ExpPhi`). -/
theorem hasX0ExponentLt_ratJetPoly {n : ℕ} (hn : 1 ≤ n) : hasX0ExponentLt (ratJetPoly n) n := by
  rw [ratJetPoly_def, eval₂_C_eq_sum]
  refine hasX0ExponentLt.sum _ _ fun e he ↦ ?_
  have hcond := mem_support_hjPoly_conditions hn he
  have hle_j : ∀ j ∈ e.support, hasX0ExponentLe (sqrtJetPoly j ^ e j) (e j * (j - 1)) := by
    intro j _
    by_cases hj0 : j = 0
    · subst hj0
      rw [sqrtJetPoly_zero, one_pow]
      exact hasX0ExponentLe_C 1 _
    · have hlt_j := hasX0ExponentLt_sqrtJetPoly (Nat.pos_of_ne_zero hj0)
      refine hasX0ExponentLe.pow ?_ (e j)
      rw [hasX0ExponentLe_iff]
      intro u hu
      have hu_lt := (hasX0ExponentLt_iff _ _).mp hlt_j hu
      omega
  have hprod_le := hasX0ExponentLe.prod e.support (fun j ↦ sqrtJetPoly j ^ e j)
    (fun j ↦ e j * (j - 1)) hle_j
  have hvars : e.support ⊆ Finset.range (n + 1) := fun j hj ↦
    (hasVarsLe_hjPoly n).vars_subset_range
      ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨e, he, hj⟩)
  have hsum_le : ∑ j ∈ e.support, e j * (j - 1) ≤ ∑ j ∈ Finset.Icc 1 n, e j * (j - 1) := by
    have h1 : ∑ j ∈ e.support, e j * (j - 1) = ∑ j ∈ Finset.range (n + 1), e j * (j - 1) :=
      Finset.sum_subset hvars fun j _ hj_not ↦ by simp [Finsupp.notMem_support_iff.mp hj_not]
    rw [h1, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
    simp
  have hsum_Icc_ord : ∑ j ∈ Finset.Icc 1 n, j * e j = 2 * n := by
    have hord := hcond.2.1
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp), zero_mul, zero_add] at hord
    exact hord
  have hsum_sub : ∑ j ∈ Finset.Icc 1 n, e j * (j - 1) + ∑ j ∈ Finset.Icc 1 n, e j = 2 * n := by
    rw [← Finset.sum_add_distrib, ← hsum_Icc_ord]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    zify [hj1]
    ring
  have hgt_n := hcond.2.2.2
  refine (hasX0ExponentLt_iff _ _).mpr fun d hd ↦ ?_
  rw [MvPolynomial.coeff_C_mul] at hd
  have hd_le := le_trans ((hasX0ExponentLe_iff _ _).mp hprod_le (right_ne_zero_of_mul hd)) hsum_le
  omega

/-- Composition identity `v_n = Q_n(1, R_1/X_0, ..., R_n/X_0^n)` (`\eqref{vnR}`). -/
theorem vRatFn_eq_eval_hjPoly_gRat (n : ℕ) {w : ℕ → ℝ} (hw0 : w 0 ≠ 0) :
    vRatFn n w =
      MvPolynomial.eval (fun k ↦ gRatComp k w)
        (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) := by
  rw [vRatFn_def, ratJetPoly_def]
  have hev : MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ)
      (MvPolynomial.eval₂ MvPolynomial.C sqrtJetPoly (hjPoly n))) =
      MvPolynomial.eval (fun k ↦ w 0 ^ k * gRatComp k w)
        (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← MvPolynomial.eval₂_assoc]
    refine MvPolynomial.eval₂_congr _ _ _ (fun {k _} _ _ ↦ ?_)
    rw [gRatComp_def, MvPolynomial.eval_map]
    have hpow : w 0 ^ k ≠ 0 := pow_ne_zero k hw0
    field_simp
  have hbi : IsBihomogeneous (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) (2 * n) (2 * n) :=
    (isBihomogeneous_hjPoly n).map (algebraMap ℚ ℝ)
  have hscale : MvPolynomial.eval (fun k ↦ w 0 ^ k * gRatComp k w)
      (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) =
      w 0 ^ (2 * n) * MvPolynomial.eval (fun k ↦ gRatComp k w)
        (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) := by
    simpa using eval_bihomogeneous_scale hbi 1 (w 0) (fun k ↦ gRatComp k w)
  rw [hev, hscale]
  have hpow : w 0 ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hw0
  field_simp

/-- Bihomogeneity of `v_n` of bidegree `(0, 2n)` (`prop:ExpPhi`). -/
theorem vRatFn_bihomogeneous (n : ℕ) {c : ℝ} (hc : c ≠ 0) (κ : ℝ) (w : ℕ → ℝ) :
    vRatFn n (fun j ↦ c * κ ^ j * w j) = κ ^ (2 * n) * vRatFn n w := by
  rw [vRatFn_def, vRatFn_def]
  have hbi : IsBihomogeneous (MvPolynomial.map (algebraMap ℚ ℝ) (ratJetPoly n)) (2 * n) (2 * n) :=
    (isBihomogeneous_ratJetPoly n).map (algebraMap ℚ ℝ)
  rw [eval_bihomogeneous_scale hbi c κ w]
  have h0 : c * κ ^ 0 * w 0 = c * w 0 := by simp
  rw [h0, mul_pow]
  have hcn : c ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hc
  field_simp

end Papers.arxiv_2211_10610
