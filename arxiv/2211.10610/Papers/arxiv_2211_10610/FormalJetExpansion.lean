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

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2211_10610.DeformedHJAndPowerSeries
public import Papers.arxiv_2211_10610.JetsAndBorel

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Jet Expansions, Inverse Jet Map, and Borel Realization

This file formalizes Subsection 4.7 of Calin Iuliu Lazaroiu, *On the slow roll expansion of
one-field cosmological models* (`arXiv:2211.10610v1`), proved under standard Lean axioms.

## Main declarations

* `formalJetExpComp`, `formalJetExp`, `prop_unjet`, `cor_IRjet`: higher-order derivatives
  `u_n^{(k)}` via `Δ_{n,k} Q_n`, the rational jet expansion components `e_n^k` of bidegree
  `(0, 2n + k)`, and the infinite-jet formula `j^∞_x(u_n) = M₀^{2n-1} √(2Φ(x)) e_n(j^∞_x(Φ))`.
* `formalJetU`, `formalJetFamilyMap`, `cor_jetIR`: the formal jet `j^∞_x(u) ∈ ℝ^ℕ⟦ε⟧` (with
  corrected `ε^{2n}` grading), the positive-degree-`1/2` homogeneous expansion family
  `e : ℝ_0^ℕ → ℝ^ℕ⟦ε⟧`, and `j^∞_x(u) = e(j^∞_x(Φ))`.
* `invJetMap`, `prop_jeteps`, `cor_rho_comp_e_eq_iota`: the quadratic inverse jet map
  `ρ : ℝ^ℕ⟦ε⟧ → ℝ^ℕ⟦ε⟧` built from `P_n`, the identities `Φ^{(n)}(x) = P_n(j^{n+1}_x(u))` and
  `j^∞_x(Φ) = ρ(j^∞_x(u))`, and the global right-inverse identity `ρ ∘ e = ι` on `posJetInfCone`
  proved via 1D Borel realization (`exists_smoothPosPotential_reducedInfJet_eq`).
* `formalJetFamilyMapErrata`, `erratum_pow_n_rho_comp_e_ne_iota`,
  `erratum_deriv_sq_sum_range_false`: explicit counterexamples verifying the `ε^n` vs `ε^{2n}`
  and `(u')^2` sum-range errata in Subsection 4.7.

## Source correspondence

* `single.tex` (Subsection 4.7, lines 3025–3189, `prop:unjet`,
  `cor:IRjet`, `cor:jetIR`, `prop:jeteps`, `ρ ∘ e = ι`).

## Formalization Notes

* In `single.tex:3076, 3087`, `j_x^∞(u)` and `e(w)` are written with `ε^n` instead of `ε^{2n}`
  despite `u = ∑ u_n ε^{2n}` (`single.tex:2194`) and `P_n` using `ε^2` (`single.tex:3119`);
  `erratum_pow_n_rho_comp_e_ne_iota` exhibits a witness in `posJetInfCone` where the `ε^n`
  definition violates `ρ(e(w)) = ι(w)` at order `ε^1`.
* In `single.tex:3163`, the displayed formula for `(u')^2` differentiates over `k, l ≥ 1` instead
  of `k, l ≥ 0`; `erratum_deriv_sq_sum_range_false` exhibits the failure at `n = 0`.
-/

public section

namespace Papers.arxiv_2211_10610

open Finset MvPolynomial
open scoped ContDiff

/-! ### 1. Higher-order derivatives of `u_n`, `prop:unjet`, and `cor:IRjet` -/

private lemma eval_bihomogeneous_scale_real {p : MvPolynomial ℕ ℝ} {d w : ℕ}
    (hp : IsBihomogeneous p d w) (c κ : ℝ) (v : ℕ → ℝ) :
    MvPolynomial.eval (fun j ↦ c * κ ^ j * v j) p =
      c ^ d * κ ^ w * MvPolynomial.eval v p := by
  rw [isBihomogeneous_iff] at hp
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hene : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hdeg : ∑ j ∈ e.support, e j = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum, jetDegWeight_apply, smul_eq_mul] using hp.1 hene
  have hord : ∑ j ∈ e.support, e j * j = w := by
    simpa [Finsupp.weight_apply, Finsupp.sum, jetOrdWeight_apply, smul_eq_mul] using hp.2 hene
  have hprod : ∏ j ∈ e.support, (c * κ ^ j * v j) ^ e j =
      (∏ j ∈ e.support, c ^ e j) * (∏ j ∈ e.support, κ ^ (e j * j)) *
        (∏ j ∈ e.support, v j ^ e j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm j (e j)]
  rw [hprod, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdeg, hord]
  ring

private lemma eval_bihomogeneous_const_real {p : MvPolynomial ℕ ℚ} {d w : ℕ}
    (hp : IsBihomogeneous p d w) (c : ℝ) (v : ℕ → ℝ) :
    MvPolynomial.eval (fun j ↦ c * v j) (MvPolynomial.map (algebraMap ℚ ℝ) p) =
      c ^ d * MvPolynomial.eval v (MvPolynomial.map (algebraMap ℚ ℝ) p) := by
  simpa using eval_bihomogeneous_scale_real (hp.map (algebraMap ℚ ℝ)) c 1 v

/-- The `k`-th component `e_n^k(w) = (Δ_{n,k} Q_n)(g_0(w), ..., g_{n+k}(w))` of the rational jet
map `e_n : ℝ_0^ℕ → ℝ^ℕ`. -/
noncomputable def formalJetExpComp (n k : ℕ) (w : ℕ → ℝ) : ℝ :=
  MvPolynomial.eval (fun j ↦ gRatComp j w)
    (MvPolynomial.map (algebraMap ℚ ℝ) (opDelta ℚ n k (hjPoly n)))

theorem formalJetExpComp_def (n k : ℕ) (w : ℕ → ℝ) :
    formalJetExpComp n k w =
      MvPolynomial.eval (fun j ↦ gRatComp j w)
        (MvPolynomial.map (algebraMap ℚ ℝ) (opDelta ℚ n k (hjPoly n))) := by
  rfl

theorem formalJetExpComp_zero_zero (w : ℕ → ℝ) : formalJetExpComp 0 0 w = 1 := by
  simp [formalJetExpComp_def]

private lemma opDelta_zero_hjPoly_zero_succ (k : ℕ) :
    opDelta ℚ 0 (k + 1) (hjPoly 0) = X 0 ^ k * X (k + 1) := by
  induction k with
  | zero =>
    rw [opDelta_one, hjPoly_zero, opD_apply, show (1 : MvPolynomial ℕ ℚ) = C 1 from rfl,
      jetDeriv_C]
    simp
  | succ k ih =>
    rw [opDelta_succ, ih, opD_apply, (jetDeriv ℚ).leibniz, (jetDeriv ℚ).leibniz_pow, jetDeriv_X,
      jetDeriv_X, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      show (2 * ((0 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) - 1 : ℤ) = (k : ℤ) by omega,
      MvPolynomial.smul_eq_C_mul, Int.cast_natCast, map_natCast]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ']
      ring

/-- At `n = 0`, `e_0^k(w) = g_k(w)` for all `k : ℕ`. -/
@[simp]
theorem formalJetExpComp_zero (k : ℕ) (w : ℕ → ℝ) :
    formalJetExpComp 0 k w = gRatComp k w := by
  cases k with
  | zero => rw [formalJetExpComp_zero_zero, gRatComp_zero]
  | succ k =>
    rw [formalJetExpComp_def, opDelta_zero_hjPoly_zero_succ]
    simp

/-- The rational jet expansion map `e_n : ℝ_0^ℕ → ℝ^ℕ` with components `e_n^k`. -/
noncomputable def formalJetExp (n : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  formalJetExpComp n k w

theorem formalJetExp_def (n : ℕ) (w : ℕ → ℝ) :
    formalJetExp n w = fun k ↦ formalJetExpComp n k w := by
  rfl

@[simp]
theorem formalJetExp_apply (n : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    formalJetExp n w k = formalJetExpComp n k w := by
  rfl

private lemma hasVarsLe_opDelta_hjPoly (n k : ℕ) :
    hasVarsLe (opDelta ℚ n k (hjPoly n)) (n + k) :=
  (hasVarsLe_hjPoly n).opDelta n k

private lemma hasVarsLe_opDelta_hjPoly_real (n k : ℕ) :
    hasVarsLe (MvPolynomial.map (algebraMap ℚ ℝ) (opDelta ℚ n k (hjPoly n))) (n + k) := by
  rw [hasVarsLe_iff]
  intro d hd j hj
  rw [MvPolynomial.coeff_map] at hd
  exact (hasVarsLe_iff _ _).mp (hasVarsLe_opDelta_hjPoly n k) (fun h0 ↦ hd (by simp [h0])) j hj

/-- Equivalence between `formalJetExpComp n k w` and `(Δ_{n,k} Q_n) ∘ g_{n+k} ∘ τ_{n+k}`. -/
theorem formalJetExpComp_eq_eval_gRatFn (n k : ℕ) (w : ℕ → ℝ) :
    formalJetExpComp n k w =
      MvPolynomial.eval (liftJet (gRatFn (n + k) (liftJet (truncJet (n + k) w))))
        (MvPolynomial.map (algebraMap ℚ ℝ) (opDelta ℚ n k (hjPoly n))) := by
  rw [formalJetExpComp_def]
  refine eval_eq_of_eqOn_le (hasVarsLe_opDelta_hjPoly_real n k) fun j hj ↦ ?_
  rw [liftJet_of_le _ hj, gRatFn_apply, gRatComp_def, gRatComp_def]
  congr 1
  · refine eval_eq_of_eqOn_le (n := j) ?_ fun m hm ↦ ?_
    · rw [hasVarsLe_iff]
      intro d hd m hm
      rw [MvPolynomial.coeff_map] at hd
      exact (hasVarsLe_iff _ _).mp (hasVarsLe_sqrtJetPoly j) (fun h0 ↦ hd (by simp [h0])) m hm
    · rw [liftJet_of_le _ (hm.trans hj), truncJet_apply]
  · rw [liftJet_of_le _ (Nat.zero_le (n + k)), truncJet_apply]

/-- Bihomogeneity of `e_n^k` of bidegree `(0, 2n + k)` (`cor:IRjet`). -/
theorem formalJetExpComp_bihomogeneous (n k : ℕ) {c : ℝ} (hc : c ≠ 0) (κ : ℝ) (w : ℕ → ℝ) :
    formalJetExpComp n k (fun j ↦ c * κ ^ j * w j) =
      κ ^ (2 * n + k) * formalJetExpComp n k w := by
  rw [formalJetExpComp_def, formalJetExpComp_def]
  simp_rw [gRatComp_bihomogeneous _ hc κ w,
    show ∀ j : ℕ, κ ^ j * gRatComp j w = 1 * κ ^ j * gRatComp j w from fun j ↦ by ring]
  have hbi : IsBihomogeneous
      (MvPolynomial.map (algebraMap ℚ ℝ) (opDelta ℚ n k (hjPoly n))) (2 * n + k) (2 * n + k) :=
    ((isBihomogeneous_hjPoly n).opDelta n k).map (algebraMap ℚ ℝ)
  rw [eval_bihomogeneous_scale_real hbi 1 κ, one_pow, one_mul]

/-- Homogeneity of `e_n^k` under `weightedScaleSeq κ` (`S(κ)`). -/
theorem formalJetExpComp_weightedScaleSeq (n k : ℕ) (κ : ℝ) (w : ℕ → ℝ) :
    formalJetExpComp n k (weightedScaleSeq κ w) = κ ^ (2 * n + k) * formalJetExpComp n k w := by
  have hseq : (weightedScaleSeq κ w : ℕ → ℝ) = fun j ↦ 1 * κ ^ j * w j :=
    funext fun j ↦ by rw [weightedScaleSeq_apply, one_mul]
  rw [hseq, formalJetExpComp_bihomogeneous n k one_ne_zero κ w]

/-- Degree-`0` homogeneity of `e_n^k` under nonzero scalar multiplication `w ↦ c • w`. -/
theorem formalJetExpComp_smul (n k : ℕ) {c : ℝ} (hc : c ≠ 0) (w : ℕ → ℝ) :
    formalJetExpComp n k (c • w) = formalJetExpComp n k w := by
  have hseq : c • w = fun j ↦ c * 1 ^ j * w j := funext fun j ↦ by simp
  rw [hseq, formalJetExpComp_bihomogeneous n k hc 1 w, one_pow, one_mul]

/-- Bihomogeneity of `e_n` under `weightedScaleSeq κ` and nonzero scalar rescaling. -/
theorem formalJetExp_weightedScaleSeq (n : ℕ) (κ : ℝ) (w : ℕ → ℝ) :
    formalJetExp n (weightedScaleSeq κ w) =
      fun k ↦ κ ^ (2 * n + k) * formalJetExp n w k :=
  funext fun k ↦ formalJetExpComp_weightedScaleSeq n k κ w

/-- Degree-`0` homogeneity of `e_n` under nonzero scalar rescaling `w ↦ c • w`. -/
theorem formalJetExp_smul (n : ℕ) {c : ℝ} (hc : c ≠ 0) (w : ℕ → ℝ) :
    formalJetExp n (c • w) = formalJetExp n w :=
  funext fun k ↦ formalJetExpComp_smul n k hc w

/-- Higher-order derivative formula `\eqref{unk}` valid for all `n, k : ℕ` (using integer
exponent `2n + k - 1` on `u₀`). -/
theorem iteratedDeriv_formalIRCoeff_eq_evalJetQ (M₀ : PosReal) (Φ : SmoothPosPotential)
    (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ (2 * n) * evalJetQ (opDelta ℚ n k (hjPoly n)) (smoothU0 M₀ Φ) x /
        (smoothU0 M₀ Φ : ℝ → ℝ) x ^ ((2 : ℤ) * n + (k : ℤ) - 1) := by
  have hfun : (formalIRCoeff M₀ Φ n : ℝ → ℝ) = fun t ↦
      (M₀.1 : ℝ) ^ (2 * n) *
        (evalJet (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) (smoothU0 M₀ Φ : ℝ → ℝ) t /
          (smoothU0 M₀ Φ : ℝ → ℝ) t ^ ((2 : ℤ) * n - 1)) := by
    ext t
    rw [formalIRCoeff_eq_evalJetQ, evalJetQ_def, mul_div_assoc]
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_evalJet_div_zpow_opDelta _ (smoothFun_contDiff (smoothU0 M₀ Φ))
      (smoothU0_ne_zero M₀ Φ x) n k,
    opDelta_map, ← evalJetQ_def, mul_div_assoc]

/-- Higher-order derivative formula for `u_n^{(k)}` in terms of `formalJetExpComp`, valid for all
`n, k : ℕ`. -/
theorem iteratedDeriv_formalIRCoeff_eq_formalJetExpComp (M₀ : PosReal) (Φ : SmoothPosPotential)
    (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * Φ.1 x) *
        formalJetExpComp n k (reducedInfJet x Φ.1) := by
  have hu0_eq : (smoothU0 M₀ Φ : ℝ → ℝ) = fun t ↦ (M₀.1 : ℝ)⁻¹ * Real.sqrt (2 * Φ.1 t) := by
    ext t
    rw [smoothU0_apply, div_eq_inv_mul]
  have hjet : ∀ j : ℕ, iteratedDeriv j (smoothU0 M₀ Φ : ℝ → ℝ) x =
      (smoothU0 M₀ Φ : ℝ → ℝ) x * gRatComp j (reducedInfJet x Φ.1) := fun j ↦ by
    rw [hu0_eq, iteratedDeriv_const_mul_field, ← hu0_eq,
      ← gRatFn_apply j (reducedInfJet x Φ.1) ⟨j, Nat.lt_succ_self j⟩]
    have hjs := cor_jsqrt j Φ.2.contDiff Φ.2.pos x le_rfl
    rw [gRatFn_apply] at hjs ⊢
    rw [show (fun m ↦ iteratedDeriv m Φ.1 x) = reducedInfJet x Φ.1 from
      (reducedInfJet_def x Φ.1).symm] at hjs
    rw [hjs, smoothU0_apply, div_eq_inv_mul]
    ring
  have heval : evalJetQ (opDelta ℚ n k (hjPoly n)) (smoothU0 M₀ Φ) x =
      (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n + k) *
        formalJetExpComp n k (reducedInfJet x Φ.1) := by
    rw [evalJetQ_def, evalJet_def]
    simp_rw [hjet]
    rw [eval_bihomogeneous_const_real ((isBihomogeneous_hjPoly n).opDelta n k),
      formalJetExpComp_def]
  have hpow : (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n + k) /
      (smoothU0 M₀ Φ : ℝ → ℝ) x ^ ((2 : ℤ) * n + (k : ℤ) - 1) =
      (smoothU0 M₀ Φ : ℝ → ℝ) x := by
    have hu0_ne : (smoothU0 M₀ Φ : ℝ → ℝ) x ≠ 0 := smoothU0_ne_zero M₀ Φ x
    rw [← zpow_natCast ((smoothU0 M₀ Φ : ℝ → ℝ) x) (2 * n + k), ← zpow_sub₀ hu0_ne]
    have hexp : ((2 * n + k : ℕ) : ℤ) - ((2 : ℤ) * n + (k : ℤ) - 1) = 1 := by omega
    rw [hexp, zpow_one]
  have hm_pow : (M₀.1 : ℝ) ^ (2 * n) * (smoothU0 M₀ Φ : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * Φ.1 x) := by
    rw [smoothU0_apply, div_eq_inv_mul, ← zpow_natCast (M₀.1 : ℝ) (2 * n),
      show ((2 : ℤ) * n - 1 : ℤ) = ((2 * n : ℕ) : ℤ) - 1 by omega,
      zpow_sub₀ (posReal_pos M₀).ne', zpow_one, div_eq_mul_inv]
    ring
  rw [iteratedDeriv_formalIRCoeff_eq_evalJetQ, heval]
  calc (M₀.1 : ℝ) ^ (2 * n) * ((smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n + k) *
          formalJetExpComp n k (reducedInfJet x Φ.1)) /
        (smoothU0 M₀ Φ : ℝ → ℝ) x ^ ((2 : ℤ) * n + (k : ℤ) - 1)
      = (M₀.1 : ℝ) ^ (2 * n) *
          ((smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n + k) /
            (smoothU0 M₀ Φ : ℝ → ℝ) x ^ ((2 : ℤ) * n + (k : ℤ) - 1)) *
          formalJetExpComp n k (reducedInfJet x Φ.1) := by ring
    _ = (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * Φ.1 x) *
          formalJetExpComp n k (reducedInfJet x Φ.1) := by rw [hpow, hm_pow]

/-- Higher-order derivatives of `u_n` (`prop:unjet`, `\eqref{unk}` and `\eqref{unkPhi}`): for
all `n ≥ 1`, `k ≥ 0`, and `x : ℝ`. -/
theorem prop_unjet (M₀ : PosReal) (Φ : SmoothPosPotential) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (x : ℝ) :
    (iteratedDeriv k (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ (2 * n) * evalJetQ (opDelta ℚ n k (hjPoly n)) (smoothU0 M₀ Φ) x /
          (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n + k - 1)) ∧
      (iteratedDeriv k (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * Φ.1 x) *
          MvPolynomial.eval (liftJet (gRatFn (n + k) (fun m ↦ iteratedDeriv m Φ.1 x)))
            (MvPolynomial.map (algebraMap ℚ ℝ) (opDelta ℚ n k (hjPoly n)))) := by
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_formalIRCoeff_eq_evalJetQ]
    have hexp : (2 : ℤ) * n + (k : ℤ) - 1 = ((2 * n + k - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  · rw [iteratedDeriv_formalIRCoeff_eq_formalJetExpComp, formalJetExpComp_def]
    congr 1
    refine eval_eq_of_eqOn_le (hasVarsLe_opDelta_hjPoly_real n k) fun j hj ↦ ?_
    rw [liftJet_of_le _ hj, gRatFn_apply, Fin.val_mk, reducedInfJet_def]

/-- Infinite-jet representation `j^∞_x(u_n) = M₀^{2n-1} √(2Φ(x)) e_n(j^∞_x(Φ))` (`cor:IRjet`,
componentwise form). -/
theorem cor_IRjet (M₀ : PosReal) (Φ : SmoothPosPotential) (n k : ℕ) (x : ℝ) :
    reducedInfJet x (formalIRCoeff M₀ Φ n : ℝ → ℝ) k =
      (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * Φ.1 x) *
        formalJetExpComp n k (reducedInfJet x Φ.1) := by
  rw [reducedInfJet_apply]
  exact iteratedDeriv_formalIRCoeff_eq_formalJetExpComp M₀ Φ n k x

/-- Infinite-jet representation `j^∞_x(u_n) = M₀^{2n-1} √(2Φ(x)) e_n(j^∞_x(Φ))` (`cor:IRjet`,
vector form in `ℝ^ℕ`). -/
theorem cor_IRjet_vec (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    reducedInfJet x (formalIRCoeff M₀ Φ n : ℝ → ℝ) =
      ((M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * Φ.1 x)) •
        formalJetExp n (reducedInfJet x Φ.1) :=
  funext fun k ↦ cor_IRjet M₀ Φ n k x

/-! ### 2. Formal jet `j_x^∞(u)`, expansion family `e`, and `cor:jetIR` -/

/-- The formal infinite jet `j_x^∞(u) ∈ ℝ^ℕ⟦ε⟧` at `x : ℝ`, using `ε^{2n}` powers matching
`u = ∑ u_n ε^{2n}` (`single.tex:2194`, correcting `ε^n` in `single.tex:3076`). -/
noncomputable def formalJetU (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    PowerSeries (ℕ → ℝ) :=
  PowerSeries.mk fun m ↦
    if m % 2 = 0 then reducedInfJet x (formalIRCoeff M₀ Φ (m / 2) : ℝ → ℝ) else 0

theorem formalJetU_def (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    formalJetU M₀ Φ x =
      PowerSeries.mk fun m ↦
        if m % 2 = 0 then reducedInfJet x (formalIRCoeff M₀ Φ (m / 2) : ℝ → ℝ) else 0 := by
  rfl

@[simp]
theorem coeff_two_mul_formalJetU (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (formalJetU M₀ Φ x) =
      reducedInfJet x (formalIRCoeff M₀ Φ n : ℝ → ℝ) := by
  rw [formalJetU_def, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ by omega)]
  simp

@[simp]
theorem coeff_two_mul_add_one_formalJetU (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ)
    (n : ℕ) : PowerSeries.coeff (2 * n + 1) (formalJetU M₀ Φ x) = 0 := by
  rw [formalJetU_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ by omega)]

theorem coeff_formalJetU_eq_reducedInfJet (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ)
    (m : ℕ) :
    PowerSeries.coeff m (formalJetU M₀ Φ x) =
      reducedInfJet x (PowerSeries.coeff m (formalIRFamily M₀ Φ) : SmoothFun) := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [coeff_two_mul_formalJetU, coeff_two_mul_formalIRFamily]
  · rw [coeff_two_mul_add_one_formalJetU, coeff_two_mul_add_one_formalIRFamily]
    ext k
    simp [reducedInfJet_apply]

/-- The formal IR Hamilton–Jacobi jet expansion family `e : ℝ_0^ℕ → ℝ^ℕ⟦ε⟧` using `ε^{2n}`
powers matching `u = ∑ u_n ε^{2n}` (correcting `ε^n` in `single.tex:3087`). -/
noncomputable def formalJetFamilyMap (M₀ : PosReal) (w : ℕ → ℝ) : PowerSeries (ℕ → ℝ) :=
  PowerSeries.mk fun m ↦
    if m % 2 = 0 then
      ((M₀.1 : ℝ) ^ ((2 : ℤ) * (m / 2) - 1) * Real.sqrt (2 * w 0)) • formalJetExp (m / 2) w
    else 0

theorem formalJetFamilyMap_def (M₀ : PosReal) (w : ℕ → ℝ) :
    formalJetFamilyMap M₀ w =
      PowerSeries.mk fun m ↦
        if m % 2 = 0 then
          ((M₀.1 : ℝ) ^ ((2 : ℤ) * (m / 2) - 1) * Real.sqrt (2 * w 0)) • formalJetExp (m / 2) w
        else 0 := by
  rfl

@[simp]
theorem coeff_two_mul_formalJetFamilyMap (M₀ : PosReal) (w : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (formalJetFamilyMap M₀ w) =
      ((M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * w 0)) • formalJetExp n w := by
  rw [formalJetFamilyMap_def, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ by omega)]
  simp

@[simp]
theorem coeff_two_mul_add_one_formalJetFamilyMap (M₀ : PosReal) (w : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (formalJetFamilyMap M₀ w) = 0 := by
  rw [formalJetFamilyMap_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Positive homogeneity of degree `1 / 2` of `e`: `e(ξ w) = ξ^{1/2} e(w)` for `ξ > 0`
(`single.tex:3094`). -/
theorem formalJetFamilyMap_smul (M₀ : PosReal) {ξ : ℝ} (hξ : 0 < ξ) (w : ℕ → ℝ) :
    formalJetFamilyMap M₀ (ξ • w) = Real.sqrt ξ • formalJetFamilyMap M₀ w := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_smul]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [coeff_two_mul_formalJetFamilyMap, coeff_two_mul_formalJetFamilyMap, Pi.smul_apply,
      smul_eq_mul, show 2 * (ξ * w 0) = ξ * (2 * w 0) by ring,
      Real.sqrt_mul hξ.le, formalJetExp_smul n hξ.ne' w, smul_smul]
    congr 1
    ring
  · rw [coeff_two_mul_add_one_formalJetFamilyMap, coeff_two_mul_add_one_formalJetFamilyMap,
      smul_zero]

/-- Positive homogeneity of `formalJetFamilyMap` under `ξ : PosReal`. -/
theorem formalJetFamilyMap_smul_posReal (M₀ ξ : PosReal) (w : ℕ → ℝ) :
    formalJetFamilyMap M₀ ((ξ.1 : ℝ) • w) = Real.sqrt (ξ.1 : ℝ) • formalJetFamilyMap M₀ w :=
  formalJetFamilyMap_smul M₀ (posReal_pos ξ) w

/-- Factorization `j^∞_x(u) = e(j^∞_x(Φ))` (`cor:jetIR`, `\eqref{erel}`). -/
theorem cor_jetIR (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    formalJetU M₀ Φ x = formalJetFamilyMap M₀ (reducedInfJet x Φ.1) := by
  refine PowerSeries.ext fun m ↦ ?_
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [coeff_two_mul_formalJetU, coeff_two_mul_formalJetFamilyMap, reducedInfJet_zero,
      cor_IRjet_vec]
  · rw [coeff_two_mul_add_one_formalJetU, coeff_two_mul_add_one_formalJetFamilyMap]

/-! ### 3. Inverse jet map `ρ`, `prop:jeteps`, and `ρ ∘ e = ι` -/

/-- Extract the `k`-th jet component of `w : PowerSeries (ℕ → ℝ)` as a univariate power series in
`PowerSeries ℝ`. -/
noncomputable def jetCompSeries (w : PowerSeries (ℕ → ℝ)) (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff m w k

theorem jetCompSeries_def (w : PowerSeries (ℕ → ℝ)) (k : ℕ) :
    jetCompSeries w k = PowerSeries.mk fun m ↦ PowerSeries.coeff m w k := by
  rfl

@[simp]
theorem coeff_jetCompSeries (w : PowerSeries (ℕ → ℝ)) (k m : ℕ) :
    PowerSeries.coeff m (jetCompSeries w k) = PowerSeries.coeff m w k := by
  rw [jetCompSeries_def, PowerSeries.coeff_mk]

private lemma jetCompSeries_eq_map (w : PowerSeries (ℕ → ℝ)) (k : ℕ) :
    jetCompSeries w k = PowerSeries.map (Pi.evalRingHom (fun _ : ℕ ↦ ℝ) k) w := by
  ext m
  simp

/-- The `n`-th component `P_n(w_{\leq n+1}) ∈ ℝ⟦ε⟧` of `invJetMap M₀ w`. -/
noncomputable def evalRPoly (M₀ : ℝ) (n : ℕ) (w : PowerSeries (ℕ → ℝ)) : PowerSeries ℝ :=
  MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (jetCompSeries w) (rPoly M₀ n)

theorem evalRPoly_def (M₀ : ℝ) (n : ℕ) (w : PowerSeries (ℕ → ℝ)) :
    evalRPoly M₀ n w =
      MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (jetCompSeries w) (rPoly M₀ n) := by
  rfl

/-- The quadratic inverse jet map `ρ : ℝ^ℕ⟦ε⟧ → ℝ^ℕ⟦ε⟧` sending `w` to
`(P_0(w_{\leq 1}), P_1(w_{\leq 2}), ...)` (`single.tex:3126–3130`). -/
noncomputable def invJetMap (M₀ : ℝ) (w : PowerSeries (ℕ → ℝ)) : PowerSeries (ℕ → ℝ) :=
  PowerSeries.mk fun m n ↦ PowerSeries.coeff m (evalRPoly M₀ n w)

theorem invJetMap_def (M₀ : ℝ) (w : PowerSeries (ℕ → ℝ)) :
    invJetMap M₀ w = PowerSeries.mk fun m n ↦ PowerSeries.coeff m (evalRPoly M₀ n w) := by
  rfl

@[simp]
theorem coeff_invJetMap (M₀ : ℝ) (w : PowerSeries (ℕ → ℝ)) (m n : ℕ) :
    PowerSeries.coeff m (invJetMap M₀ w) n = PowerSeries.coeff m (evalRPoly M₀ n w) := by
  rw [invJetMap_def, PowerSeries.coeff_mk]

private lemma hasVarsLe_rPoly_eval (M₀ : ℝ) (n : ℕ) {v₁ v₂ : ℕ → PowerSeries ℝ}
    (hv : ∀ k ≤ n + 1, v₁ k = v₂ k) :
    MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom v₁ (rPoly M₀ n) =
      MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom v₂ (rPoly M₀ n) := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp
    ((hasVarsLe_rPoly M₀ n).vars_subset_range
      ((MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨d, hd, hk⟩)))
  rw [hv k hk_le]

/-- `evalRPoly M₀ n w` depends only on the components `k ≤ n + 1` of `w`. -/
theorem evalRPoly_eq_trunc (M₀ : ℝ) (n : ℕ) (w : PowerSeries (ℕ → ℝ)) :
    evalRPoly M₀ n w =
      MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun k ↦ if k ≤ n + 1 then jetCompSeries w k else 0) (rPoly M₀ n) := by
  rw [evalRPoly_def]
  exact hasVarsLe_rPoly_eval M₀ n fun k hk ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- Explicit expansion of `evalRPoly` as the antidiagonal sum defining `P_n`. -/
theorem evalRPoly_eq_sum (M₀ : ℝ) (n : ℕ) (w : PowerSeries (ℕ → ℝ)) :
    evalRPoly M₀ n w =
      PowerSeries.C ((1 / 2 : ℝ) * M₀ ^ 2) * ∑ kl ∈ Finset.antidiagonal n,
        PowerSeries.C ((n.factorial : ℝ) / ((kl.1.factorial : ℝ) * (kl.2.factorial : ℝ))) *
          (jetCompSeries w kl.1 * jetCompSeries w kl.2 -
            PowerSeries.C (M₀ ^ 2) * PowerSeries.X ^ 2 *
              (jetCompSeries w (kl.1 + 1) * jetCompSeries w (kl.2 + 1))) := by
  rw [evalRPoly_def]
  change MvPolynomial.eval₂Hom Polynomial.coeToPowerSeries.ringHom (jetCompSeries w)
      (rPoly M₀ n) = _
  rw [rPoly_def]
  have hC : ∀ r : ℝ, Polynomial.coeToPowerSeries.ringHom (Polynomial.C r) = PowerSeries.C r :=
    fun r ↦ by ext m; simp [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.coeff_C]
  have hX : Polynomial.coeToPowerSeries.ringHom Polynomial.X =
      (PowerSeries.X : PowerSeries ℝ) := by
    ext m
    simp [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.coeff_X]
  have hEps : Polynomial.coeToPowerSeries.ringHom (Polynomial.C (M₀ ^ 2) * Polynomial.X ^ 2) =
      PowerSeries.C (M₀ ^ 2) * (PowerSeries.X : PowerSeries ℝ) ^ 2 := by
    rw [map_mul, hC, RingHom.map_pow Polynomial.coeToPowerSeries.ringHom Polynomial.X 2, hX]
  rw [map_mul, MvPolynomial.eval₂Hom_C, hC, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [map_mul, MvPolynomial.eval₂Hom_C, hC, map_sub, map_mul, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C, hEps, map_mul,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']

private lemma seriesDeriv_const_mul (c : ℝ) (u : PowerSeries SmoothFun) :
    seriesDeriv (PowerSeries.C (algebraMap ℝ SmoothFun c) * u) =
      PowerSeries.C (algebraMap ℝ SmoothFun c) * seriesDeriv u := by
  rw [seriesDeriv_mul, seriesDeriv_C_algebraMap, mul_zero, add_zero]

private lemma seriesDeriv_const_X_sq_mul (c : ℝ) (u : PowerSeries SmoothFun) :
    seriesDeriv (PowerSeries.C (algebraMap ℝ SmoothFun c) * PowerSeries.X ^ 2 * u) =
      PowerSeries.C (algebraMap ℝ SmoothFun c) * PowerSeries.X ^ 2 * seriesDeriv u := by
  rw [mul_assoc, seriesDeriv_const_mul, seriesDeriv_X_pow_mul, mul_assoc]

private lemma seriesDeriv_iterate_const_X_sq_mul (n : ℕ) (c : ℝ)
    (u : PowerSeries SmoothFun) :
    seriesDeriv^[n] (PowerSeries.C (algebraMap ℝ SmoothFun c) * PowerSeries.X ^ 2 * u) =
      PowerSeries.C (algebraMap ℝ SmoothFun c) * PowerSeries.X ^ 2 * seriesDeriv^[n] u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      seriesDeriv_const_X_sq_mul]

private lemma seriesDeriv_iterate_C (n : ℕ) (f : SmoothFun) :
    seriesDeriv^[n] (PowerSeries.C f) = PowerSeries.C (smoothDeriv^[n] f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, seriesDeriv_C]

private lemma seriesDeriv_iterate_mul (n : ℕ) (a b : PowerSeries SmoothFun) :
    seriesDeriv^[n] (a * b) =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k • (seriesDeriv^[k] a * seriesDeriv^[n - k] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_nsmul, seriesDeriv_mul, nsmul_add, Finset.sum_add_distrib]
    have hsplit1 :
        ∑ k ∈ Finset.range (n + 1),
            n.choose k • (seriesDeriv^[k] a * seriesDeriv (seriesDeriv^[n - k] b)) =
          n.choose 0 • (seriesDeriv^[0] a * seriesDeriv^[n + 1] b) +
            ∑ k ∈ Finset.Ico 1 (n + 1),
              n.choose k • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b) := by
      rw [show Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) from by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp)]
      congr 1
      · simp [Function.iterate_succ_apply']
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        rw [← Function.iterate_succ_apply' seriesDeriv, Nat.succ_eq_add_one,
          show n - k + 1 = n + 1 - k by omega]
    have hsplit2 :
        ∑ k ∈ Finset.range (n + 1),
            n.choose k • (seriesDeriv^[n - k] b * seriesDeriv (seriesDeriv^[k] a)) =
          (∑ k ∈ Finset.Ico 1 (n + 1),
              n.choose (k - 1) • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) +
            n.choose n • (seriesDeriv^[n + 1] a * seriesDeriv^[0] b) := by
      have hshift :
          ∑ k ∈ Finset.range (n + 1),
              n.choose k • (seriesDeriv^[n - k] b * seriesDeriv (seriesDeriv^[k] a)) =
            ∑ j ∈ Finset.Ico 1 (n + 2),
              n.choose (j - 1) • (seriesDeriv^[j] a * seriesDeriv^[n + 1 - j] b) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
            by have := (Finset.mem_Ico.mp hj).1; omega⟩)
          (fun k _ ↦ by
            rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply' seriesDeriv,
              Nat.succ_eq_add_one, mul_comm, show n + 1 - (k + 1) = n - k by omega])
      rw [hshift, Finset.sum_Ico_succ_top (by omega)]
      simp
    have hrhs :
        ∑ k ∈ Finset.range (n + 2),
            (n + 1).choose k • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b) =
          (n + 1).choose 0 • (seriesDeriv^[0] a * seriesDeriv^[n + 1] b) +
            (∑ k ∈ Finset.Ico 1 (n + 1),
              (n + 1).choose k • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) +
            (n + 1).choose (n + 1) • (seriesDeriv^[n + 1] a * seriesDeriv^[0] b) := by
      rw [Finset.sum_range_succ,
        show Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) from by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, tsub_zero, add_assoc]
    rw [hsplit1, hsplit2, hrhs]
    simp only [Nat.choose_zero_right, Nat.choose_self]
    have hmid :
        (∑ k ∈ Finset.Ico 1 (n + 1),
            n.choose k • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) +
          (∑ k ∈ Finset.Ico 1 (n + 1),
            n.choose (k - 1) • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) =
          ∑ k ∈ Finset.Ico 1 (n + 1),
            (n + 1).choose k • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel, ← add_nsmul, Nat.choose_succ_succ', add_comm]
    rw [show (1 • (seriesDeriv^[0] a * seriesDeriv^[n + 1] b) +
          ∑ k ∈ Finset.Ico 1 (n + 1),
            n.choose k • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) +
        ((∑ k ∈ Finset.Ico 1 (n + 1),
            n.choose (k - 1) • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) +
          1 • (seriesDeriv^[n + 1] a * seriesDeriv^[0] b)) =
        1 • (seriesDeriv^[0] a * seriesDeriv^[n + 1] b) +
          ((∑ k ∈ Finset.Ico 1 (n + 1),
              n.choose k • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) +
            ∑ k ∈ Finset.Ico 1 (n + 1),
              n.choose (k - 1) • (seriesDeriv^[k] a * seriesDeriv^[n + 1 - k] b)) +
          1 • (seriesDeriv^[n + 1] a * seriesDeriv^[0] b) by abel,
      hmid]

private lemma seriesDeriv_iterate_mul_antidiagonal (n : ℕ) (a b : PowerSeries SmoothFun) :
    seriesDeriv^[n] (a * b) =
      ∑ kl ∈ Finset.antidiagonal n,
        ((n.factorial : ℝ) / ((kl.1.factorial : ℝ) * (kl.2.factorial : ℝ))) •
          (seriesDeriv^[kl.1] a * seriesDeriv^[kl.2] b) := by
  rw [seriesDeriv_iterate_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ ((n.factorial : ℝ) / ((k.factorial : ℝ) * (l.factorial : ℝ))) •
      (seriesDeriv^[k] a * seriesDeriv^[l] b))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hmul : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by
      exact_mod_cast (by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hkn)
    have hne : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact eq_div_of_mul_eq hne hmul
  rw [← hch, Nat.cast_smul_eq_nsmul]

private noncomputable def evalAtSmoothFunRingHom (x : ℝ) : SmoothFun →+* ℝ where
  toFun f := (f : ℝ → ℝ) x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma coeff_seriesDeriv_iterate (k m : ℕ) (u : PowerSeries SmoothFun) :
    PowerSeries.coeff m (seriesDeriv^[k] u) = smoothDeriv^[k] (PowerSeries.coeff m u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_seriesDeriv, ih]

private lemma map_evalAt_seriesDeriv_iterate_formalIRFamily (M₀ : PosReal)
    (Φ : SmoothPosPotential) (x : ℝ) (k : ℕ) :
    PowerSeries.map (evalAtSmoothFunRingHom x) (seriesDeriv^[k] (formalIRFamily M₀ Φ)) =
      jetCompSeries (formalJetU M₀ Φ x) k := by
  ext m
  rw [PowerSeries.coeff_map, coeff_jetCompSeries, coeff_formalJetU_eq_reducedInfJet,
    reducedInfJet_apply, coeff_seriesDeriv_iterate, iteratedDeriv_smoothFun_eq]
  rfl

private lemma seriesDeriv_iterate_sub (n : ℕ) (a b : PowerSeries SmoothFun) :
    seriesDeriv^[n] (a - b) = seriesDeriv^[n] a - seriesDeriv^[n] b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_sub, ih]

/-- Higher-order identity `prop:jeteps`: `\eqref{jeteqneps}` (`Φ^{(n)}(x) = P_n(j_x^{n+1}(u))`)
and `\eqref{jeteqeps}` (`j_x^∞(Φ) = ρ(j_x^∞(u))`). -/
theorem prop_jeteps (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (∀ n : ℕ, PowerSeries.C (iteratedDeriv n Φ.1 x) = evalRPoly (M₀.1 : ℝ) n (formalJetU M₀ Φ x)) ∧
      PowerSeries.C (reducedInfJet x Φ.1) = invJetMap (M₀.1 : ℝ) (formalJetU M₀ Φ x) := by
  have h1 : ∀ n : ℕ,
      PowerSeries.C (iteratedDeriv n Φ.1 x) = evalRPoly (M₀.1 : ℝ) n (formalJetU M₀ Φ x) := by
    intro n
    let U := formalIRFamily M₀ Φ
    have hsq := congrArg (seriesDeriv^[n]) (formalIRFamily_sq_eq M₀ Φ)
    rw [seriesDeriv_iterate_sub, sq U, sq (seriesDeriv U), seriesDeriv_iterate_mul_antidiagonal,
      seriesDeriv_iterate_const_X_sq_mul, seriesDeriv_iterate_mul_antidiagonal,
      seriesDeriv_iterate_C] at hsq
    have hmap := congrArg (PowerSeries.map (evalAtSmoothFunRingHom x)) hsq
    have h_mul_const : ∀ (c : ℝ) (f : PowerSeries SmoothFun),
        PowerSeries.map (evalAtSmoothFunRingHom x)
          (PowerSeries.C (algebraMap ℝ SmoothFun c) * f) =
          PowerSeries.C c * PowerSeries.map (evalAtSmoothFunRingHom x) f := fun c f ↦ by
      rw [map_mul, PowerSeries.map_C]
      rfl
    have h_smul_map : ∀ (r : ℝ) (f : PowerSeries SmoothFun),
        PowerSeries.map (evalAtSmoothFunRingHom x) (r • f) =
          PowerSeries.C r * PowerSeries.map (evalAtSmoothFunRingHom x) f := by
      intro r f
      ext m
      rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_map]
      rfl
    have h_rhs_map :
        PowerSeries.map (evalAtSmoothFunRingHom x)
          (PowerSeries.C (smoothDeriv^[n]
            (algebraMap ℝ SmoothFun (2 / (M₀.1 : ℝ) ^ 2) * smoothPhi Φ))) =
          PowerSeries.C ((2 / (M₀.1 : ℝ) ^ 2) * iteratedDeriv n Φ.1 x) := by
      rw [PowerSeries.map_C]
      congr 1
      have hlin : ∀ k, smoothDeriv^[k]
            (algebraMap ℝ SmoothFun (2 / (M₀.1 : ℝ) ^ 2) * smoothPhi Φ) =
          (2 / (M₀.1 : ℝ) ^ 2 : ℝ) • (smoothDeriv^[k] (smoothPhi Φ)) := fun k ↦ by
        rw [← Algebra.smul_def]
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
      rw [hlin n, evalAtSmoothFunRingHom]
      simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Subalgebra.coe_smul,
        Pi.smul_apply, smul_eq_mul, ← iteratedDeriv_smoothFun_eq]
      rw [funext (smoothPhi_apply Φ)]
    rw [map_sub, map_sum, mul_assoc (PowerSeries.C (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2))),
      h_mul_const, map_mul,
      RingHom.map_pow (PowerSeries.map (evalAtSmoothFunRingHom x)) PowerSeries.X 2,
      PowerSeries.map_X, map_sum, h_rhs_map] at hmap
    dsimp only [U] at hmap
    simp_rw [h_smul_map, map_mul, ← Function.iterate_succ_apply seriesDeriv,
      map_evalAt_seriesDeriv_iterate_formalIRFamily] at hmap
    have hscale := congrArg (PowerSeries.C ((1 / 2 : ℝ) * (M₀.1 : ℝ) ^ 2) * ·) hmap
    rw [← map_mul PowerSeries.C, ← map_mul PowerSeries.C,
      show (1 / 2 : ℝ) * (M₀.1 : ℝ) ^ 2 * (2 / (M₀.1 : ℝ) ^ 2 * iteratedDeriv n Φ.1 x) =
        iteratedDeriv n Φ.1 x from by
      have hm0 : (M₀.1 : ℝ) ≠ 0 := (posReal_pos M₀).ne'
      field_simp] at hscale
    rw [← hscale, evalRPoly_eq_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    simp only [Nat.succ_eq_add_one]
    ring
  refine ⟨h1, ?_⟩
  refine PowerSeries.ext fun m ↦ funext fun n ↦ ?_
  rw [coeff_invJetMap, ← h1 n, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp [reducedInfJet_apply]

/-- Truncated `(n+1)`-jet form of `\eqref{jeteqneps}` (`Φ^{(n)}(x) = P_n(j_x^{n+1}(u))`). -/
theorem prop_jeteps_trunc (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) (n : ℕ) :
    PowerSeries.C (iteratedDeriv n Φ.1 x) =
      MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun k ↦ if k ≤ n + 1 then jetCompSeries (formalJetU M₀ Φ x) k else 0)
        (rPoly (M₀.1 : ℝ) n) := by
  rw [(prop_jeteps M₀ Φ x).1 n, evalRPoly_eq_trunc]

/-- Corollary `cor:rho_comp_e_eq_iota` (`single.tex:3172–3188`): `ρ ∘ e = ι` on `posJetInfCone`,
proved via 1D positive-cone Borel realization. -/
theorem cor_rho_comp_e_eq_iota (M₀ : PosReal) {w : ℕ → ℝ} (hw : w ∈ posJetInfCone) :
    invJetMap (M₀.1 : ℝ) (formalJetFamilyMap M₀ w) = PowerSeries.C w := by
  obtain ⟨Φ, hΦ⟩ := exists_smoothPosPotential_reducedInfJet_eq 0 ((mem_posJetInfCone_iff w).mp hw)
  rw [← hΦ, ← cor_jetIR M₀ Φ 0, (prop_jeteps M₀ Φ 0).2]

/-! ### 4. Erratum #4 counterexamples (`single.tex:3076, 3087, 3163, 3174`) -/

/-- Erroneous version of `formalJetFamilyMap` using `ε^n` instead of `ε^{2n}` (`single.tex:3087`).
-/
noncomputable def formalJetFamilyMapErrata (M₀ : PosReal) (w : ℕ → ℝ) :
    PowerSeries (ℕ → ℝ) :=
  PowerSeries.mk fun n ↦
    ((M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * w 0)) • formalJetExp n w

theorem formalJetFamilyMapErrata_def (M₀ : PosReal) (w : ℕ → ℝ) :
    formalJetFamilyMapErrata M₀ w =
      PowerSeries.mk fun n ↦
        ((M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * w 0)) • formalJetExp n w := by
  rfl

@[simp]
theorem coeff_formalJetFamilyMapErrata (M₀ : PosReal) (w : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (formalJetFamilyMapErrata M₀ w) =
      ((M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * Real.sqrt (2 * w 0)) • formalJetExp n w := by
  rw [formalJetFamilyMapErrata_def, PowerSeries.coeff_mk]

/-- Witness for Erratum #4 (`single.tex:3076, 3087, 3174`): using `ε^n` in `e` causes
`ρ(e_err(w)) ≠ ι(w)` at the `ε^1` coefficient of component `0`, which evaluates to `1 / 4 ≠ 0`
at `M₀ = 1` and `w = (1, 1, 0, 0, ...) ∈ posJetInfCone`. -/
theorem erratum_pow_n_rho_comp_e_ne_iota :
    let w : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
    w ∈ posJetInfCone ∧
      PowerSeries.coeff 1 (invJetMap 1 (formalJetFamilyMapErrata 1 w)) 0 = 1 / 4 ∧
      PowerSeries.coeff 1 (PowerSeries.C w) 0 = 0 ∧
      invJetMap 1 (formalJetFamilyMapErrata 1 w) ≠ PowerSeries.C w := by
  intro w
  have hw_pos : w ∈ posJetInfCone := by
    rw [mem_posJetInfCone_iff]
    norm_num [w]
  have hw0 : w 0 = 1 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hg1 : gRatComp 1 w = 1 / 2 := by
    rw [gRatComp_def, sqrtJetPoly_one]
    simp [hw0, hw1]
  have he00 : formalJetExpComp 0 0 w = 1 := formalJetExpComp_zero_zero w
  have he10 : formalJetExpComp 1 0 w = 1 / 8 := by
    rw [formalJetExpComp_def, opDelta_zero, hjPoly_one]
    simp [hg1]
    norm_num
  have hjet0 : PowerSeries.coeff 0 (jetCompSeries (formalJetFamilyMapErrata 1 w) 0) =
      Real.sqrt 2 := by
    rw [coeff_jetCompSeries, coeff_formalJetFamilyMapErrata]
    simp [he00, hw0]
  have hjet1 : PowerSeries.coeff 1 (jetCompSeries (formalJetFamilyMapErrata 1 w) 0) =
      Real.sqrt 2 / 8 := by
    rw [coeff_jetCompSeries, coeff_formalJetFamilyMapErrata]
    simp [he10, hw0]
    ring
  have hcoeff1 :
      PowerSeries.coeff 1 (invJetMap 1 (formalJetFamilyMapErrata 1 w)) 0 = 1 / 4 := by
    rw [coeff_invJetMap, evalRPoly_eq_sum]
    have hanti : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [hanti, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, div_one, one_pow, map_one, one_mul]
    rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (by omega)]
    have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    rw [hanti1, Finset.sum_pair (by decide), hjet0, hjet1, sub_zero]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    linarith [hsq2]
  have hC1 : PowerSeries.coeff 1 (PowerSeries.C w) 0 = 0 := by
    rw [PowerSeries.coeff_C_of_ne_zero one_ne_zero]
    rfl
  refine ⟨hw_pos, hcoeff1, hC1, fun heq ↦ ?_⟩
  have h0 := congrFun (congrArg (PowerSeries.coeff 1) heq) 0
  rw [hcoeff1, hC1] at h0
  norm_num at h0

/-- Counterexample for Erratum #4 (`single.tex:3163`): restricting the Leibniz sum for
`(d^n / dx^n)[(u')^2]` to `k, l ≥ 1` vanishes at `n = 0`, whereas `(id'(0))^2 = 1 ≠ 0`. -/
theorem erratum_deriv_sq_sum_range_false :
    (∑ kl ∈ (Finset.antidiagonal 0).filter (fun kl ↦ 1 ≤ kl.1 ∧ 1 ≤ kl.2),
        ((0 : ℕ).factorial : ℝ) / ((kl.1.factorial : ℝ) * (kl.2.factorial : ℝ)) *
          iteratedDeriv (kl.1 + 1) (id : ℝ → ℝ) 0 *
          iteratedDeriv (kl.2 + 1) (id : ℝ → ℝ) 0) = 0 ∧
      iteratedDeriv 0 (fun x ↦ deriv (id : ℝ → ℝ) x ^ 2) 0 = 1 ∧
      (0 : ℝ) ≠ 1 := by
  have hemp : (Finset.antidiagonal 0).filter (fun kl ↦ 1 ≤ kl.1 ∧ 1 ≤ kl.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro kl hkl
    rw [Finset.mem_antidiagonal] at hkl
    omega
  refine ⟨by rw [hemp, Finset.sum_empty], ?_, zero_ne_one⟩
  simp

end Papers.arxiv_2211_10610
