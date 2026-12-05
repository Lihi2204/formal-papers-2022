module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Evaluating Error Bound for Physics-Informed Neural Networks on Linear Dynamical
   Systems", arXiv:2207.01114 (v1), https://arxiv.org/abs/2207.01114. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2207_01114.FirstOrder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Bounds for Higher-Order Linear ODEs with Constant Coefficients

Formalization of Section 4.2 (`section:higher-order`), Appendix A
(`appendix:2nd-order-limit-derivation`), and Appendix B (`appendix:higher-order-proof`) of
`arXiv:2207.01114v1` for monic `n`-th order linear ODEs
`u^(n) + a_{n-1} u^(n-1) + ... + a_0 u = f` with characteristic polynomial
`p_c(x) = x^n + a_{n-1} x^{n-1} + ... + a_0 = ∏ (x + λ_k + i ω_k)`.

## Main declarations

- `charPolyOfCoeffs`: characteristic polynomial `x^n + ∑_{k < n} a_k x^k`.
- `diffOp`, `cascadeOp`: polynomial differential operator and its first-order cascade
  factorization over the complex roots of `p_c`.
- `iteratedKernel`: integral-recurrence kernel `Φ_n(t; λ)` well-defined for arbitrary
  (possibly repeated or zero) damping parameters `λ : List ℝ`.
- `distinctKernel`: closed-form formula of Appendix B (`appendix:higher-order-proof`) for
  pairwise distinct nonzero `λ_k`, proved equal to `iteratedKernel`, monotone, and tending to
  `∏ λ_j⁻¹` as `t → ∞` when `λ_k > 0`.
- `secondOrderMasterPhi`, `secondOrder_bound_of_pos`, `secondOrder_limit_lambda2_zero`,
  `secondOrder_limit_both_zero`: second-order master formula (`eq:2nd-order-bound-master`,
  shifted cleanly to `t - t₀`), `λ₁, λ₂ > 0` bound, and Appendix A limit derivations
  (`eq:2nd-order-lambda2=0`, `eq:2nd-order-lambda1=lambda2=0`).
- `higherOrder_abs_error_le_kernel`, `higherOrder_abs_error_le`,
  `higherOrder_abs_error_isBigO`: general `n`-th order error bounds `O(ε t^m)`.
- `higherOrder_secondOrder_witness`: non-vacuity witness on a genuine damped oscillator.

## Source correspondence

- `section:higher-order` (`eq:higher-order-ode`, `eq:higher-order-polynomial`,
  `eq:2nd-order-bound-master`, `eq:2nd-order-lambda2=0`, `eq:2nd-order-lambda1=lambda2=0`,
  Proposition) in `main.tex`.
- `appendix:2nd-order-limit-derivation` and `appendix:higher-order-proof` in
  `main.tex`.

## Implementation notes

Equations `eq:2nd-order-bound-master`, `eq:2nd-order-lambda2=0`, and
`eq:2nd-order-lambda1=lambda2=0` omit `- t₀` (implicitly taking `t₀ = 0`), and the closed-form
`ϕ_n` in `appendix:higher-order-proof` divides by `λ_j - λ_k` and `λ_j`; we formulate all
general bounds in terms of `t - t₀` and the integral-recurrence kernel `iteratedKernel` (which
needs no distinctness or nonvanishing) and establish equivalence with `distinctKernel` when
parameters are pairwise distinct and nonzero. See `Papers/arxiv-2207.01114/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2207_01114

open Complex MeasureTheory Filter Asymptotics Polynomial
open scoped Topology intervalIntegral

section DifferentialOperator

/-- Characteristic polynomial `p_c(x) = x^n + ∑_{k < n} a_k x^k` for a monic `n`-th order
constant-coefficient linear ODE. -/
noncomputable def charPolyOfCoeffs {n : ℕ} (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + ∑ k : Fin n, C (a k) * X ^ (k : ℕ)

theorem charPolyOfCoeffs_def {n : ℕ} (a : Fin n → ℂ) :
    charPolyOfCoeffs a = X ^ n + ∑ k : Fin n, C (a k) * X ^ (k : ℕ) := by
  rfl

theorem monic_charPolyOfCoeffs {n : ℕ} (a : Fin n → ℂ) : (charPolyOfCoeffs a).Monic := by
  rw [charPolyOfCoeffs_def]
  have hdeg : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).degree < (X ^ n : ℂ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe n)]
    intro k _
    calc (C (a k) * X ^ (k : ℕ)).degree
      _ ≤ (C (a k)).degree + (X ^ (k : ℕ)).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (k : ℕ) := by
        gcongr
        · exact Polynomial.degree_C_le
        · rw [Polynomial.degree_X_pow]
      _ = ((k : ℕ) : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.isLt
  exact (Polynomial.monic_X_pow n).add_of_left hdeg

theorem natDegree_charPolyOfCoeffs {n : ℕ} (a : Fin n → ℂ) :
    (charPolyOfCoeffs a).natDegree = n := by
  rw [charPolyOfCoeffs_def]
  have hdeg : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree < n ∨
      ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = 0 := by
    by_cases hn : n = 0
    · subst hn; right; simp
    · left
      calc (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree
        _ ≤ Finset.univ.sup (fun k : Fin n ↦ (C (a k) * X ^ (k : ℕ)).natDegree) :=
          Polynomial.natDegree_sum_le _ _
        _ < n := by
          rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero hn)]
          intro k _
          calc (C (a k) * X ^ (k : ℕ)).natDegree
            _ ≤ (C (a k)).natDegree + (X ^ (k : ℕ)).natDegree := Polynomial.natDegree_mul_le
            _ = (k : ℕ) := by simp
            _ < n := k.isLt
  rcases hdeg with hlt | h0
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt),
      Polynomial.natDegree_X_pow]
  · simp [h0]

/-- Differential operator `L_p u(t) = ∑_{k ≤ natDegree p} p.coeff k * u^(k)(t)`. -/
noncomputable def diffOp (p : ℂ[X]) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * iteratedDeriv k u t

theorem diffOp_def (p : ℂ[X]) (u : ℝ → ℂ) (t : ℝ) :
    diffOp p u t = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * iteratedDeriv k u t := by
  rfl

/-- Evaluation of `diffOp` on `charPolyOfCoeffs a` recovers
`u^(n)(t) + ∑_{k < n} a_k * u^(k)(t)`. -/
theorem diffOp_charPolyOfCoeffs {n : ℕ} (a : Fin n → ℂ) (u : ℝ → ℂ) (t : ℝ) :
    diffOp (charPolyOfCoeffs a) u t =
      iteratedDeriv n u t + ∑ k : Fin n, a k * iteratedDeriv (k : ℕ) u t := by
  rw [diffOp_def, natDegree_charPolyOfCoeffs, Finset.sum_range_succ]
  have htop : (charPolyOfCoeffs a).coeff n = 1 := by
    have hlead : (charPolyOfCoeffs a).coeff (charPolyOfCoeffs a).natDegree = 1 :=
      (monic_charPolyOfCoeffs a).leadingCoeff
    rwa [natDegree_charPolyOfCoeffs] at hlead
  rw [htop, one_mul, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (charPolyOfCoeffs a).coeff k * iteratedDeriv k u t)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : (charPolyOfCoeffs a).coeff (k : ℕ) = a k := by
    rw [charPolyOfCoeffs_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun hk ↦ False.elim ((Nat.ne_of_lt k.isLt) hk)), zero_add,
      Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hjk (Fin.ext h.symm))
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hcoeff]

/-- Cascaded first-order differential operator `((d/dt + c₀) ∘ ... ∘ (d/dt + c_{n-1})) u`. -/
noncomputable def cascadeOp : List ℂ → (ℝ → ℂ) → (ℝ → ℂ)
  | [], u => u
  | c :: cs, u => fun t ↦ deriv (cascadeOp cs u) t + c * cascadeOp cs u t

@[simp]
theorem cascadeOp_nil (u : ℝ → ℂ) : cascadeOp [] u = u := by rfl

theorem cascadeOp_cons (c : ℂ) (cs : List ℂ) (u : ℝ → ℂ) (t : ℝ) :
    cascadeOp (c :: cs) u t = deriv (cascadeOp cs u) t + c * cascadeOp cs u t := by rfl

private lemma monic_list_map_X_add_C (cs : List ℂ) :
    (cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod.Monic := by
  induction cs with
  | nil => simp [Polynomial.monic_one]
  | cons c cs ih =>
    simpa [List.map_cons, List.prod_cons] using (Polynomial.monic_X_add_C c).mul ih

private lemma natDegree_list_map_X_add_C (cs : List ℂ) :
    (cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod.natDegree = cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
    have hq : (cs.map (fun d ↦ Polynomial.X + Polynomial.C d)).prod.Monic :=
      monic_list_map_X_add_C cs
    rw [List.map_cons, List.prod_cons, Polynomial.natDegree_mul hc.ne_zero hq.ne_zero,
      Polynomial.natDegree_X_add_C, ih, List.length_cons, add_comm]

private lemma contDiff_cascadeOp (cs : List ℂ) :
    ∀ {m : ℕ} {u : ℝ → ℂ}, ContDiff ℝ (cs.length + m) u → ContDiff ℝ m (cascadeOp cs u) := by
  induction cs with
  | nil => intro m u hu; simpa using hu
  | cons c cs ih =>
    intro m u hu
    have hprev : ContDiff ℝ (m + 1) (cascadeOp cs u) := ih (by
      simpa [List.length_cons, add_assoc, add_left_comm, add_comm] using hu)
    have hderiv : ContDiff ℝ m (deriv (cascadeOp cs u)) := (contDiff_succ_iff_deriv.mp hprev).2.2
    have hmul : ContDiff ℝ m (fun t ↦ c * cascadeOp cs u t) :=
      contDiff_const.mul (hprev.of_le (by exact_mod_cast Nat.le_succ m))
    exact hderiv.add hmul

private lemma diffOp_X_add_C_mul (c : ℂ) {q : ℂ[X]} (hq : q ≠ 0) {u : ℝ → ℂ}
    (hu : ContDiff ℝ (q.natDegree + 1) u) (t : ℝ) :
    diffOp ((Polynomial.X + Polynomial.C c) * q) u t =
      deriv (diffOp q u) t + c * diffOp q u t := by
  have hdeg : ((Polynomial.X + Polynomial.C c) * q).natDegree = q.natDegree + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C c).ne_zero hq,
      Polynomial.natDegree_X_add_C, add_comm]
  have hderiv : HasDerivAt (diffOp q u)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * deriv (iteratedDeriv k u) t) t := by
    refine HasDerivAt.fun_sum (u := Finset.range (q.natDegree + 1))
      (A := fun k y ↦ q.coeff k * iteratedDeriv k u y)
      (A' := fun k ↦ q.coeff k * deriv (iteratedDeriv k u) t) (x := t) fun k hk ↦ ?_
    have hklt : k < q.natDegree + 1 := Finset.mem_range.mp hk
    have hdk : Differentiable ℝ (iteratedDeriv k u) :=
      hu.differentiable_iteratedDeriv k (by exact_mod_cast hklt)
    exact (hdk t).hasDerivAt.const_mul (q.coeff k)
  rw [diffOp_def, hdeg, hderiv.deriv]
  have hcoeff : ∀ k : ℕ, ((Polynomial.X + Polynomial.C c) * q).coeff k =
      (Polynomial.X * q).coeff k + c * q.coeff k := fun k ↦ by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  simp_rw [hcoeff, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Polynomial.coeff_X_mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_X_mul, iteratedDeriv_succ]
  · rw [Finset.sum_range_succ,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree),
      mul_zero, zero_mul, add_zero, diffOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- `cascadeOp cs u` equals `diffOp (∏_{c ∈ cs} (X + C c)) u` when `u` is `C^{cs.length}`. -/
theorem cascadeOp_eq_diffOp :
    ∀ (cs : List ℂ) (u : ℝ → ℂ),
      ContDiff ℝ cs.length u →
      ∀ t : ℝ, cascadeOp cs u t =
        diffOp ((cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod) u t := by
  intro cs
  induction cs with
  | nil => intro u _ t; simp [cascadeOp_nil, diffOp_def]
  | cons c cs ih =>
    intro u hu t
    have hu_prev : ContDiff ℝ cs.length u := hu.of_le (by exact_mod_cast Nat.le_succ cs.length)
    have hfun : cascadeOp cs u =
        diffOp ((cs.map (fun d ↦ Polynomial.X + Polynomial.C d)).prod) u :=
      funext fun τ ↦ ih u hu_prev τ
    set q : ℂ[X] := (cs.map (fun d ↦ Polynomial.X + Polynomial.C d)).prod
    have hq_monic : q.Monic := monic_list_map_X_add_C cs
    have hq_deg : q.natDegree = cs.length := natDegree_list_map_X_add_C cs
    have hu_q : ContDiff ℝ (q.natDegree + 1) u := by
      simpa [hq_deg, List.length_cons] using hu
    rw [cascadeOp_cons, hfun, List.map_cons, List.prod_cons, diffOp_X_add_C_mul c hq_monic.ne_zero
      hu_q t]

/-- Fundamental theorem of algebra factorization of `charPolyOfCoeffs a` into linear factors
`X + C c_k`, where `c_k = λ_k + i ω_k` are the negated roots. -/
theorem exists_root_params_charPolyOfCoeffs {n : ℕ} (a : Fin n → ℂ) :
    ∃ cs : List ℂ, cs.length = n ∧
      charPolyOfCoeffs a = (cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod ∧
      (cs : Multiset ℂ) = (charPolyOfCoeffs a).roots.map (- ·) := by
  set p : ℂ[X] := charPolyOfCoeffs a
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_prod : p = (p.roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod :=
    hp_splits.eq_prod_roots_of_monic (monic_charPolyOfCoeffs a)
  obtain ⟨cs, hcs⟩ := Quotient.exists_rep (p.roots.map (- ·))
  change (cs : Multiset ℂ) = p.roots.map (- ·) at hcs
  refine ⟨cs, ?_, ?_, hcs⟩
  · change (cs : Multiset ℂ).card = n
    rw [hcs, Multiset.card_map, ← hp_splits.natDegree_eq_card_roots, natDegree_charPolyOfCoeffs]
  · have hprod_mset : (cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod =
        ((cs : Multiset ℂ).map (fun c ↦ Polynomial.X + Polynomial.C c)).prod := by simp
    rw [hprod_mset, hcs, Multiset.map_map]
    conv_lhs => rw [hp_prod]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp [sub_eq_add_neg])

/-- Second-order characteristic polynomial factorization into linear factors. -/
theorem secondOrder_charPoly_factorized (c₁ c₂ : ℂ) :
    (Polynomial.X + Polynomial.C c₁) * (Polynomial.X + Polynomial.C c₂) =
      Polynomial.X ^ 2 + Polynomial.C (c₁ + c₂) * Polynomial.X + Polynomial.C (c₁ * c₂) := by
  simp only [map_add, map_mul]
  ring

end DifferentialOperator

section IteratedKernelAndAppendixB

private lemma hasDerivAt_real_exp_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  exact ((Real.hasDerivAt_exp (a * t)).scomp t hlin).congr_deriv (smul_eq_mul _ _)

private lemma hasDerivAt_real_exp_neg_mul_sub (a t₀ t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-a * (x - t₀))) (-a * Real.exp (-a * (t - t₀))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -a * (x - t₀)) (-a) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-a)
  exact ((Real.hasDerivAt_exp (-a * (t - t₀))).scomp t hlin).congr_deriv (smul_eq_mul _ _)

/-- Iterated integral kernel `Φ_n(t; λ)` defined recursively for arbitrary damping parameters
`lams : List ℝ` by `Φ_0 ≡ 1` and
`Φ_{n+1}(t; lam :: lams) = exp(-lam * t) ∫_{t₀}^t exp(lam * τ) Φ_n(τ; lams) dτ`. -/
noncomputable def iteratedKernel : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | lam :: lams, t₀, t =>
      Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * iteratedKernel lams t₀ τ

@[simp]
theorem iteratedKernel_nil (t₀ t : ℝ) : iteratedKernel [] t₀ t = 1 := by rfl

theorem iteratedKernel_cons (lam : ℝ) (lams : List ℝ) (t₀ t : ℝ) :
    iteratedKernel (lam :: lams) t₀ t =
      Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * iteratedKernel lams t₀ τ := by
  rfl

@[simp]
theorem iteratedKernel_at_t₀ (lam : ℝ) (lams : List ℝ) (t₀ : ℝ) :
    iteratedKernel (lam :: lams) t₀ t₀ = 0 := by
  rw [iteratedKernel_cons, intervalIntegral.integral_same, mul_zero]

theorem continuous_iteratedKernel (lams : List ℝ) (t₀ : ℝ) :
    Continuous (fun t ↦ iteratedKernel lams t₀ t) := by
  induction lams with
  | nil => simpa [iteratedKernel_nil] using continuous_const
  | cons lam lams ih =>
    have hcont : Continuous (fun τ ↦ Real.exp (lam * τ) * iteratedKernel lams t₀ τ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ih
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) t₀)

theorem iteratedKernel_nonneg (lams : List ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ iteratedKernel lams t₀ t := by
  induction lams generalizing t with
  | nil => simp
  | cons lam lams ih =>
    rw [iteratedKernel_cons]
    exact mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg ht fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (ih hτ.1))

theorem hasDerivAt_iteratedKernel (lam : ℝ) (lams : List ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun x ↦ iteratedKernel (lam :: lams) t₀ x)
      (iteratedKernel lams t₀ t - lam * iteratedKernel (lam :: lams) t₀ t) t := by
  set g : ℝ → ℝ := fun τ ↦ Real.exp (lam * τ) * iteratedKernel lams t₀ τ
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_iteratedKernel lams t₀)
  have hJ : HasDerivAt (fun x ↦ ∫ τ in t₀..x, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t₀ t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hcancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  refine ((hasDerivAt_real_exp_mul (-lam) t).mul hJ).congr_deriv ?_
  simp only [iteratedKernel_cons, g]
  calc
    (-lam * Real.exp (-lam * t)) *
        (∫ τ in t₀..t, Real.exp (lam * τ) * iteratedKernel lams t₀ τ) +
      Real.exp (-lam * t) * (Real.exp (lam * t) * iteratedKernel lams t₀ t)
        = (Real.exp (-lam * t) * Real.exp (lam * t)) * iteratedKernel lams t₀ t -
            lam * (Real.exp (-lam * t) *
              ∫ τ in t₀..t, Real.exp (lam * τ) * iteratedKernel lams t₀ τ) := by ring
    _ = iteratedKernel lams t₀ t -
          lam * (Real.exp (-lam * t) *
            ∫ τ in t₀..t, Real.exp (lam * τ) * iteratedKernel lams t₀ τ) := by
          rw [hcancel, one_mul]

private lemma eq_zero_of_hasDerivAt_add_mul_eq_zero {a t₀ : ℝ} {w : ℝ → ℝ}
    (hw₀ : w t₀ = 0) (hw : ∀ t, HasDerivAt w (-a * w t) t) (t : ℝ) : w t = 0 := by
  set F : ℝ → ℝ := fun x ↦ Real.exp (a * x) * w x
  have hF : ∀ x, HasDerivAt F 0 x := fun x ↦ by
    convert (hasDerivAt_real_exp_mul a x).mul (hw x) using 1; ring
  have hconst : F t = F t₀ :=
    is_const_of_deriv_eq_zero (fun x ↦ (hF x).differentiableAt) (fun x ↦ (hF x).deriv) t t₀
  have hFt : Real.exp (a * t) * w t = 0 := by simpa [F, hw₀] using hconst
  exact (mul_eq_zero.mp hFt).resolve_left (Real.exp_ne_zero _)

theorem iteratedKernel_swap (a b : ℝ) (lams : List ℝ) (t₀ t : ℝ) :
    iteratedKernel (a :: b :: lams) t₀ t = iteratedKernel (b :: a :: lams) t₀ t := by
  set phi : ℝ → ℝ := iteratedKernel lams t₀
  set g₁ : ℝ → ℝ := iteratedKernel (b :: lams) t₀
  set g : ℝ → ℝ := iteratedKernel (a :: b :: lams) t₀
  set y : ℝ → ℝ := iteratedKernel (a :: lams) t₀
  set h : ℝ → ℝ := iteratedKernel (b :: a :: lams) t₀
  set w : ℝ → ℝ := fun x ↦ g₁ x + (b - a) * g x
  have hw_eq : ∀ x, w x = y x := fun x ↦
    sub_eq_zero.mp (eq_zero_of_hasDerivAt_add_mul_eq_zero (a := a) (t₀ := t₀)
      (w := fun z ↦ w z - y z) (by simp [w, g₁, g, y]) (fun z ↦ by
        have hwz : HasDerivAt w ((phi z - b * g₁ z) + (b - a) * (g₁ z - a * g z)) z :=
          (hasDerivAt_iteratedKernel b lams t₀ z).add
            ((hasDerivAt_iteratedKernel a (b :: lams) t₀ z).const_mul (b - a))
        convert hwz.sub (hasDerivAt_iteratedKernel a lams t₀ z) using 1
        simp only [w]; ring) x)
  refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_add_mul_eq_zero (a := b) (t₀ := t₀)
    (w := fun z ↦ g z - h z) (by simp [g, h]) (fun z ↦ ?_) t)
  convert (hasDerivAt_iteratedKernel a (b :: lams) t₀ z).sub
    (hasDerivAt_iteratedKernel b (a :: lams) t₀ z) using 1
  have hwz : g₁ z + (b - a) * g z = y z := hw_eq z
  linarith

theorem iteratedKernel_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) (t₀ t : ℝ) :
    iteratedKernel l₁ t₀ t = iteratedKernel l₂ t₀ t := by
  induction h generalizing t with
  | nil => rfl
  | cons x _ ih =>
    simp only [iteratedKernel_cons]; congr 2; ext τ; exact congrArg (Real.exp (x * τ) * ·) (ih τ)
  | swap x y l => exact iteratedKernel_swap y x l t₀ t
  | trans _ _ ih₁ ih₂ => exact (ih₁ t).trans (ih₂ t)

theorem iteratedKernel_reverse (lams : List ℝ) (t₀ t : ℝ) :
    iteratedKernel lams.reverse t₀ t = iteratedKernel lams t₀ t :=
  iteratedKernel_perm (List.reverse_perm lams) t₀ t

private lemma iteratedKernel_eq_integral_comp_sub (lam : ℝ) (lams : List ℝ) (t₀ t : ℝ) :
    iteratedKernel (lam :: lams) t₀ t =
      ∫ s in (0 : ℝ)..(t - t₀), Real.exp (-lam * s) * iteratedKernel lams t₀ (t - s) := by
  rw [iteratedKernel_cons, ← intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun τ ↦ Real.exp (-lam * (t - τ)) * iteratedKernel lams t₀ τ)
    (a := (0 : ℝ)) (b := t - t₀) t
  simp only [sub_zero, sub_sub_cancel] at hcomp
  rw [hcomp]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem iteratedKernel_monotone (lams : List ℝ) {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    iteratedKernel lams t₀ t₁ ≤ iteratedKernel lams t₀ t₂ := by
  induction lams generalizing t₁ t₂ with
  | nil => simp
  | cons lam lams ih =>
    rw [iteratedKernel_eq_integral_comp_sub, iteratedKernel_eq_integral_comp_sub]
    set f₁ : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * iteratedKernel lams t₀ (t₁ - s)
    set f₂ : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * iteratedKernel lams t₀ (t₂ - s)
    have hf₁_cont : Continuous f₁ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_iteratedKernel lams t₀).comp (continuous_const.sub continuous_id))
    have hf₂_cont : Continuous f₂ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_iteratedKernel lams t₀).comp (continuous_const.sub continuous_id))
    have hsplit : ∫ s in (0 : ℝ)..(t₂ - t₀), f₂ s =
        (∫ s in (0 : ℝ)..(t₁ - t₀), f₂ s) + ∫ s in (t₁ - t₀)..(t₂ - t₀), f₂ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf₂_cont.intervalIntegrable _ _) (hf₂_cont.intervalIntegrable _ _)).symm
    have h1 : ∫ s in (0 : ℝ)..(t₁ - t₀), f₁ s ≤ ∫ s in (0 : ℝ)..(t₁ - t₀), f₂ s :=
      intervalIntegral.integral_mono_on (sub_nonneg.mpr ht₀)
        (hf₁_cont.intervalIntegrable _ _) (hf₂_cont.intervalIntegrable _ _) fun s hs ↦
          mul_le_mul_of_nonneg_left (ih (by linarith [hs.2]) (by linarith)) (Real.exp_pos _).le
    have h2 : 0 ≤ ∫ s in (t₁ - t₀)..(t₂ - t₀), f₂ s :=
      intervalIntegral.integral_nonneg (sub_le_sub_right ht₁₂ t₀) fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (iteratedKernel_nonneg lams (by linarith [hs.2]))
    linarith

private lemma prod_filter_pos_of_nonneg (lams : List ℝ) :
    0 < (lams.filter (0 < ·)).prod := by
  classical
  induction lams with
  | nil => simp
  | cons lam lams ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.prod_cons]
      have hlam : 0 < lam := by simpa using h
      exact mul_pos hlam ih
    · exact ih

theorem iteratedKernel_le_of_nonneg (lams : List ℝ) (hnonneg : ∀ lam ∈ lams, 0 ≤ lam)
    {t₀ t : ℝ} (ht : t₀ ≤ t) :
    let posProd := (lams.filter (0 < ·)).prod
    let zeroCount := lams.countP (· = 0)
    iteratedKernel lams t₀ t ≤ (t - t₀) ^ zeroCount / ((zeroCount.factorial : ℝ) * posProd) := by
  classical
  induction lams generalizing t with
  | nil => simp
  | cons lam lams ih =>
    intro posProd zeroCount
    have hlam0 : 0 ≤ lam := hnonneg lam List.mem_cons_self
    have hlams : ∀ x ∈ lams, 0 ≤ x := fun x hx ↦ hnonneg x (List.mem_cons_of_mem lam hx)
    have hposProd_tail : 0 < (lams.filter (0 < ·)).prod := prod_filter_pos_of_nonneg lams
    set m := lams.countP (· = 0)
    set P := (lams.filter (0 < ·)).prod
    have hdenom_pos : 0 < (m.factorial : ℝ) * P :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) hposProd_tail
    rcases lt_or_eq_of_le hlam0 with hpos | rfl
    · have hzero : zeroCount = m := by simp [zeroCount, m, hpos.ne']
      have hprod : posProd = lam * P := by simp [posProd, P, hpos]
      rw [hzero, hprod, iteratedKernel_cons]
      have hmono_int :
          ∫ τ in t₀..t, Real.exp (lam * τ) * iteratedKernel lams t₀ τ ≤
            ∫ τ in t₀..t, Real.exp (lam * τ) * ((t - t₀) ^ m / ((m.factorial : ℝ) * P)) := by
        refine intervalIntegral.integral_mono_on ht
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_iteratedKernel lams t₀)).intervalIntegrable _ _)
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            continuous_const).intervalIntegrable _ _) fun τ hτ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hpow : (τ - t₀) ^ m ≤ (t - t₀) ^ m :=
          pow_le_pow_left₀ (sub_nonneg.mpr hτ.1) (sub_le_sub_right hτ.2 t₀) m
        exact (ih hlams hτ.1).trans (div_le_div_of_nonneg_right hpow hdenom_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hmono_int (Real.exp_pos (-lam * t)).le
      rw [intervalIntegral.integral_mul_const, ← mul_assoc,
        exp_neg_mul_integral_exp_eq hpos.ne'] at hmul
      have hbound : (1 - Real.exp (lam * (t₀ - t))) / lam ≤ 1 / lam :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (lam * (t₀ - t))]) hpos.le
      calc
        Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * iteratedKernel lams t₀ τ
            ≤ ((1 - Real.exp (lam * (t₀ - t))) / lam) *
                ((t - t₀) ^ m / ((m.factorial : ℝ) * P)) := hmul
        _ ≤ (1 / lam) * ((t - t₀) ^ m / ((m.factorial : ℝ) * P)) :=
          mul_le_mul_of_nonneg_right hbound
            (div_nonneg (pow_nonneg (sub_nonneg.mpr ht) m) hdenom_pos.le)
        _ = (t - t₀) ^ m / ((m.factorial : ℝ) * (lam * P)) := by ring
    · have hzero : zeroCount = m + 1 := by simp [zeroCount, m]
      have hprod : posProd = P := by simp [posProd, P]
      rw [hzero, hprod, iteratedKernel_cons]
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
      have hmono_int :
          ∫ τ in t₀..t, iteratedKernel lams t₀ τ ≤
            ∫ τ in t₀..t, (τ - t₀) ^ m / ((m.factorial : ℝ) * P) :=
        intervalIntegral.integral_mono_on ht
          ((continuous_iteratedKernel lams t₀).intervalIntegrable _ _)
          ((((continuous_id.sub continuous_const).pow m).div_const _).intervalIntegrable _ _)
          fun τ hτ ↦ ih hlams hτ.1
      refine hmono_int.trans_eq ?_
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
        (fun x ↦ x ^ m) t₀, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne, hm1_ne, hposProd_tail.ne']

private lemma tendsto_exp_neg_mul_integral_of_tendsto {lam t₀ L : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_lim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t ↦ Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * g τ)
      atTop (𝓝 (L / lam)) := by
  have hdecomp : ∀ t : ℝ,
      Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * g τ =
        L * ((1 - Real.exp (lam * (t₀ - t))) / lam) +
          Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * (g τ - L) := by
    intro t
    have h1 : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * g τ) volume t₀ t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hg_cont).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * L) volume t₀ t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable _ _
    have hsplit : (∫ τ in t₀..t, Real.exp (lam * τ) * (g τ - L)) =
        (∫ τ in t₀..t, Real.exp (lam * τ) * g τ) -
          ∫ τ in t₀..t, Real.exp (lam * τ) * L := by
      rw [← intervalIntegral.integral_sub h1 h2]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    have hsplit' : (∫ τ in t₀..t, Real.exp (lam * τ) * g τ) =
        (∫ τ in t₀..t, Real.exp (lam * τ)) * L +
          ∫ τ in t₀..t, Real.exp (lam * τ) * (g τ - L) := by
      rw [hsplit, intervalIntegral.integral_mul_const]; ring
    rw [hsplit', mul_add, ← mul_assoc, exp_neg_mul_integral_exp_eq hlam.ne']
    ring
  simp_rw [hdecomp]
  have hterm1 : Tendsto (fun t ↦ L * ((1 - Real.exp (lam * (t₀ - t))) / lam))
      atTop (𝓝 (L / lam)) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (lam * (t₀ - t))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hneg := (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hlam tendsto_id)).atBot_add (tendsto_const_nhds (x := lam * t₀))
      exact hneg.congr fun t ↦ by simp only [Function.comp_apply, id_eq]; ring
    have hsub := (tendsto_const_nhds (x := L)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).div_const lam)
    simpa [div_eq_mul_inv] using hsub
  have hterm2 : Tendsto (fun t ↦ Real.exp (-lam * t) *
      ∫ τ in t₀..t, Real.exp (lam * τ) * (g τ - L)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases Metric.tendsto_atTop.mp hg_lim (δ * lam / 2) (by positivity) with ⟨T₀, hT₀⟩
    set T := max t₀ T₀
    set C : ℝ := ∫ τ in t₀..T, Real.exp (lam * τ) * (g τ - L)
    have hC_lim : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * |C|) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop hlam tendsto_id)).congr fun t ↦ by
            simp only [Function.comp_apply, id_eq]; ring)
      simpa using hexp.mul_const |C|
    rcases Metric.tendsto_atTop.mp hC_lim (δ / 2) (by positivity) with ⟨T₁, hT₁⟩
    refine ⟨max T T₁, fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left T T₁).trans ht
    have hC_bound : Real.exp (-lam * t) * |C| < δ / 2 := by
      have h := hT₁ t ((le_max_right T T₁).trans ht)
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))] at h
    have hf_cont : Continuous (fun τ ↦ Real.exp (lam * τ) * (g τ - L)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hg_cont.sub continuous_const)
    have hsplit : (∫ τ in t₀..t, Real.exp (lam * τ) * (g τ - L)) =
        C + ∫ τ in T..t, Real.exp (lam * τ) * (g τ - L) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have htail : |∫ τ in T..t, Real.exp (lam * τ) * (g τ - L)| ≤
        ∫ τ in T..t, Real.exp (lam * τ) * (δ * lam / 2) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le htT (ae_of_all _ fun τ hτ ↦ ?_)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hdist : |g τ - L| ≤ δ * lam / 2 := by
        simpa [Real.dist_eq] using (hT₀ τ ((le_max_right t₀ T₀).trans hτ.1.le)).le
      exact mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le
    have htail2 : Real.exp (-lam * t) * |∫ τ in T..t, Real.exp (lam * τ) * (g τ - L)| ≤
        δ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left htail (Real.exp_pos (-lam * t)).le
      rw [intervalIntegral.integral_mul_const, ← mul_assoc,
        exp_neg_mul_integral_exp_eq hlam.ne'] at h1
      have h2 : (1 - Real.exp (lam * (T - t))) / lam ≤ 1 / lam :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (lam * (T - t))]) hlam.le
      have h3 : ((1 - Real.exp (lam * (T - t))) / lam) * (δ * lam / 2) ≤
          (1 / lam) * (δ * lam / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      exact h1.trans (h3.trans_eq (by field_simp [hlam.ne']))
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _), hsplit]
    have htri : Real.exp (-lam * t) * |C + ∫ τ in T..t, Real.exp (lam * τ) * (g τ - L)| ≤
        Real.exp (-lam * t) * |C| +
          Real.exp (-lam * t) * |∫ τ in T..t, Real.exp (lam * τ) * (g τ - L)| := by
      calc
        Real.exp (-lam * t) * |C + ∫ τ in T..t, Real.exp (lam * τ) * (g τ - L)|
            ≤ Real.exp (-lam * t) * (|C| + |∫ τ in T..t, Real.exp (lam * τ) * (g τ - L)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
        _ = _ := by ring
    linarith
  simpa using hterm1.add hterm2

theorem tendsto_iteratedKernel_atTop (lams : List ℝ) (hpos : ∀ lam ∈ lams, 0 < lam) (t₀ : ℝ) :
    Tendsto (fun t ↦ iteratedKernel lams t₀ t) atTop (𝓝 (lams.prod⁻¹)) := by
  induction lams with
  | nil => simp
  | cons lam lams ih =>
    have hlam : 0 < lam := hpos lam List.mem_cons_self
    have hlams : ∀ x ∈ lams, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem lam hx)
    have hlim := tendsto_exp_neg_mul_integral_of_tendsto (t₀ := t₀) hlam
      (continuous_iteratedKernel lams t₀) (ih hlams)
    simpa [iteratedKernel_cons, List.prod_cons, div_eq_mul_inv, mul_comm] using hlim

/-- Closed-form kernel for pairwise distinct nonzero damping parameters `lams : List ℝ`. -/
noncomputable def distinctKernel (lams : List ℝ) (t₀ t : ℝ) : ℝ :=
  lams.prod⁻¹ -
    ∑ k : Fin lams.length,
      Real.exp (-lams[k] * (t - t₀)) /
        (lams[k] * ∏ j ∈ Finset.univ.erase k, (lams[j] - lams[k]))

theorem distinctKernel_def (lams : List ℝ) (t₀ t : ℝ) :
    distinctKernel lams t₀ t =
      lams.prod⁻¹ -
        ∑ k : Fin lams.length,
          Real.exp (-lams[k] * (t - t₀)) /
            (lams[k] * ∏ j ∈ Finset.univ.erase k, (lams[j] - lams[k])) := by
  rfl

private lemma list_prod_eq_fin_prod (l : List ℝ) :
    l.prod = ∏ j : Fin l.length, l[j] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, ih]
    exact (Fin.prod_univ_succ (fun j : Fin (l.length + 1) ↦ (a :: l)[j])).symm

private lemma list_prod_ne_zero {l : List ℝ} (hne : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hne a List.mem_cons_self) (ih fun x hx ↦ hne x (List.mem_cons_of_mem a hx))

theorem distinctKernel_at_t₀ {lams : List ℝ} (hne_empty : lams ≠ [])
    (hnd : lams.Nodup) (hne : ∀ x ∈ lams, x ≠ 0) (t₀ : ℝ) :
    distinctKernel lams t₀ t₀ = 0 := by
  rw [distinctKernel_def]
  set v : Fin lams.length → ℝ := fun k ↦ lams[k]
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin lams.length)) :=
    fun i _ j _ hij ↦ (List.nodup_iff_injective_getElem.mp hnd) hij
  have hnonempty : (Finset.univ : Finset (Fin lams.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil hne_empty⟩, Finset.mem_univ _⟩
  have heval := congrArg (Polynomial.eval 0) (Lagrange.interpolate_one hvs hnonempty)
  rw [Lagrange.interpolate_eq_sum, Polynomial.eval_one, ← Polynomial.coe_evalRingHom, map_sum]
    at heval
  have hprod_ne : lams.prod ≠ 0 := list_prod_ne_zero hne
  have hsum : (1 : ℝ) = lams.prod * ∑ k : Fin lams.length,
      1 / (v k * ∏ j ∈ Finset.univ.erase k, (v j - v k)) := by
    calc
      (1 : ℝ) = ∑ k : Fin lams.length,
          (1 / ∏ j ∈ Finset.univ.erase k, (v k - v j)) *
            ∏ j ∈ Finset.univ.erase k, (-v j) := by
        simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] using heval.symm
      _ = ∑ k : Fin lams.length,
          (∏ j ∈ Finset.univ.erase k, v j) / ∏ j ∈ Finset.univ.erase k, (v j - v k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_div_mul_eq_div, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hdiff : v j - v k ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hjk (hvs (Finset.mem_univ _) (Finset.mem_univ _) h)
        have hdiff' : v k - v j ≠ 0 := fun h ↦ hdiff (by linarith)
        field_simp [hdiff, hdiff']; ring
      _ = lams.prod * ∑ k : Fin lams.length,
          1 / (v k * ∏ j ∈ Finset.univ.erase k, (v j - v k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hvk : v k ≠ 0 := hne (lams[k]) (List.getElem_mem _)
        have hsplit : lams.prod = v k * ∏ j ∈ Finset.univ.erase k, v j := by
          rw [list_prod_eq_fin_prod, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ k)]
        rw [hsplit]; field_simp [hvk]
  have hinv : lams.prod⁻¹ =
      ∑ k : Fin lams.length, 1 / (v k * ∏ j ∈ Finset.univ.erase k, (v j - v k)) := by
    simpa [hprod_ne] using congrArg (lams.prod⁻¹ * ·) hsum
  simp only [sub_self, mul_zero, Real.exp_zero]
  rw [← hinv, sub_self]

private lemma finset_erase_succ_eq {n : ℕ} (j : Fin n) :
    Finset.univ.erase j.succ = insert (0 : Fin (n + 1)) ((Finset.univ.erase j).image Fin.succ) := by
  ext x
  cases x using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero j).symm]
  | succ i => simp [Fin.succ_inj]

private lemma hasDerivAt_distinctKernel_rec {lam : ℝ} {lams : List ℝ}
    (hnd : (lam :: lams).Nodup) (hne : ∀ x ∈ lam :: lams, x ≠ 0) (t₀ t : ℝ) :
    HasDerivAt (fun x ↦ distinctKernel (lam :: lams) t₀ x)
      (distinctKernel lams t₀ t - lam * distinctKernel (lam :: lams) t₀ t) t := by
  have hlam_ne : lam ≠ 0 := hne lam List.mem_cons_self
  have hnotmem : lam ∉ lams := (List.nodup_cons.mp hnd).1
  set D : Fin (lams.length + 1) → ℝ := fun k ↦
    (lam :: lams)[k] * ∏ j ∈ Finset.univ.erase k, ((lam :: lams)[j] - (lam :: lams)[k])
  have hterm : ∀ k : Fin (lams.length + 1),
      HasDerivAt (fun x ↦ Real.exp (-(lam :: lams)[k] * (x - t₀)) / D k)
        (-(lam :: lams)[k] * Real.exp (-(lam :: lams)[k] * (t - t₀)) / D k) t :=
    fun k ↦ (hasDerivAt_real_exp_neg_mul_sub ((lam :: lams)[k]) t₀ t).div_const (D k)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k x ↦ Real.exp (-(lam :: lams)[k] * (x - t₀)) / D k)
    (A' := fun k ↦ -(lam :: lams)[k] * Real.exp (-(lam :: lams)[k] * (t - t₀)) / D k)
    (x := t) fun k _ ↦ hterm k
  refine ((hasDerivAt_const t ((lam :: lams).prod⁻¹)).sub hsum).congr_deriv ?_
  have h0_eq : (lam :: lams)[(0 : Fin (lams.length + 1))] = lam := rfl
  have hsucc_eq : ∀ j : Fin lams.length, (lam :: lams)[j.succ] = lams[j] := fun _ ↦ rfl
  have hD_succ : ∀ j : Fin lams.length,
      D j.succ = (lam - lams[j]) *
        (lams[j] * ∏ i ∈ Finset.univ.erase j, (lams[i] - lams[j])) := by
    intro j
    dsimp only [D]
    rw [finset_erase_succ_eq j, Finset.prod_insert (by simp),
      Finset.prod_image (fun a _ b _ hab ↦ Fin.succ_injective _ hab)]
    simp only [h0_eq, hsucc_eq]
    ring
  have hne_diff : ∀ j : Fin lams.length, lam - lams[j] ≠ 0 :=
    fun j heq ↦ hnotmem (sub_eq_zero.mp heq ▸ List.getElem_mem _)
  rw [zero_sub, distinctKernel_def, distinctKernel_def, List.prod_cons]
  change -(_) = lams.prod⁻¹ - _ -
    lam * ((lam * lams.prod)⁻¹ -
      ∑ k : Fin (lams.length + 1), Real.exp (-(lam :: lams)[k] * (t - t₀)) / D k)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hprod_inv : lam * (lam * lams.prod)⁻¹ = lams.prod⁻¹ := by field_simp [hlam_ne]
  have htail :
      -(∑ j : Fin lams.length, -(lam :: lams)[j.succ] *
          Real.exp (-(lam :: lams)[j.succ] * (t - t₀)) / D j.succ) -
        lam * (∑ j : Fin lams.length,
          Real.exp (-(lam :: lams)[j.succ] * (t - t₀)) / D j.succ) =
      -(∑ j : Fin lams.length,
          Real.exp (-lams[j] * (t - t₀)) /
            (lams[j] * ∏ i ∈ Finset.univ.erase j, (lams[i] - lams[j]))) := by
    rw [Finset.mul_sum, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hsucc_eq, hD_succ j]
    have hd : lam - lams[j] ≠ 0 := hne_diff j
    field_simp [hd]; ring
  have h0 : -(-(lam :: lams)[(0 : Fin (lams.length + 1))] *
        Real.exp (-(lam :: lams)[(0 : Fin (lams.length + 1))] * (t - t₀)) / D 0) -
      lam * (Real.exp (-(lam :: lams)[(0 : Fin (lams.length + 1))] * (t - t₀)) / D 0) = 0 := by
    rw [h0_eq]; ring
  linarith [h0, htail, hprod_inv]

theorem distinctKernel_eq_iteratedKernel {lams : List ℝ}
    (hnd : lams.Nodup) (hne : ∀ x ∈ lams, x ≠ 0) (t₀ t : ℝ) :
    distinctKernel lams t₀ t = iteratedKernel lams t₀ t := by
  induction lams generalizing t with
  | nil => simp [distinctKernel_def]
  | cons lam lams ih =>
    have hnd_tail : lams.Nodup := (List.nodup_cons.mp hnd).2
    have hne_tail : ∀ x ∈ lams, x ≠ 0 := fun x hx ↦ hne x (List.mem_cons_of_mem lam hx)
    refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_add_mul_eq_zero (a := lam) (t₀ := t₀)
      (w := fun x ↦ distinctKernel (lam :: lams) t₀ x - iteratedKernel (lam :: lams) t₀ x)
      ?_ (fun x ↦ ?_) t)
    · rw [distinctKernel_at_t₀ (List.cons_ne_nil lam lams) hnd hne, iteratedKernel_at_t₀, sub_zero]
    · have hd1 := hasDerivAt_distinctKernel_rec hnd hne t₀ x
      have hd2 := hasDerivAt_iteratedKernel lam lams t₀ x
      rw [ih hnd_tail hne_tail x] at hd1
      convert hd1.sub hd2 using 1; ring

theorem hasDerivAt_distinctKernel {lams : List ℝ} (hne : ∀ x ∈ lams, x ≠ 0) (t₀ t : ℝ) :
    HasDerivAt (fun x ↦ distinctKernel lams t₀ x)
      (∑ k : Fin lams.length,
        Real.exp (-lams[k] * (t - t₀)) /
          ∏ j ∈ Finset.univ.erase k, (lams[j] - lams[k])) t := by
  set S : Fin lams.length → ℝ := fun k ↦ ∏ j ∈ Finset.univ.erase k, (lams[j] - lams[k])
  have hterm : ∀ k : Fin lams.length,
      HasDerivAt (fun x ↦ Real.exp (-lams[k] * (x - t₀)) / (lams[k] * S k))
        (-Real.exp (-lams[k] * (t - t₀)) / S k) t := by
    intro k
    have hlk : lams[k] ≠ 0 := hne (lams[k]) (List.getElem_mem _)
    convert (hasDerivAt_real_exp_neg_mul_sub (lams[k]) t₀ t).div_const (lams[k] * S k) using 1
    field_simp [hlk]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k x ↦ Real.exp (-lams[k] * (x - t₀)) / (lams[k] * S k))
    (A' := fun k ↦ -Real.exp (-lams[k] * (t - t₀)) / S k) (x := t) fun k _ ↦ hterm k
  refine ((hasDerivAt_const t (lams.prod⁻¹)).sub hsum).congr_deriv ?_
  simp only [S, zero_sub, neg_div, Finset.sum_neg_distrib, neg_neg]

theorem distinctKernel_deriv_nonneg {lams : List ℝ} (hnd : lams.Nodup)
    (hne : ∀ x ∈ lams, x ≠ 0) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ ∑ k : Fin lams.length,
      Real.exp (-lams[k] * (t - t₀)) /
        ∏ j ∈ Finset.univ.erase k, (lams[j] - lams[k]) := by
  set g : ℝ → ℝ := fun x ↦
    ∑ k : Fin lams.length,
      Real.exp (-lams[k] * (x - t₀)) / ∏ j ∈ Finset.univ.erase k, (lams[j] - lams[k])
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hmono : MonotoneOn (distinctKernel lams t₀) (Set.Ici t₀) := by
    intro a ha b _ hab
    rw [distinctKernel_eq_iteratedKernel hnd hne t₀ a,
      distinctKernel_eq_iteratedKernel hnd hne t₀ b]
    exact iteratedKernel_monotone lams ha hab
  have hpos_Ioi : ∀ x ∈ Set.Ioi t₀, 0 ≤ g x := by
    intro x (hx : t₀ < x)
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ h ↦ ne_of_gt h
    have h0 := (hasDerivAt_distinctKernel hne t₀ x).tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) hsub)
    have hlim : Tendsto (fun δ ↦ δ⁻¹ * (distinctKernel lams t₀ (x + δ) - distinctKernel lams t₀ x))
        (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
      convert h0 using 2
    refine ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_)
    have hxδ : t₀ ≤ x + δ := by linarith
    exact mul_nonneg (inv_nonneg.mpr hδ.le)
      (sub_nonneg.mpr (hmono hx.le hxδ (by linarith)))
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact hpos_Ioi t hlt
  · exact ge_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin hpos_Ioi)

end IteratedKernelAndAppendixB

section SecondOrderAndAppendixA

/-- Closed-form second-order error kernel `ϕ(t; λ₁, λ₂)`, shifted to `t - t₀`. -/
noncomputable def secondOrderMasterPhi (lam₁ lam₂ t₀ t : ℝ) : ℝ :=
  (1 / (lam₁ * lam₂)) *
    (1 - (lam₁ * Real.exp (-lam₂ * (t - t₀)) - lam₂ * Real.exp (-lam₁ * (t - t₀))) /
      (lam₁ - lam₂))

theorem secondOrderMasterPhi_def (lam₁ lam₂ t₀ t : ℝ) :
    secondOrderMasterPhi lam₁ lam₂ t₀ t =
      (1 / (lam₁ * lam₂)) *
        (1 - (lam₁ * Real.exp (-lam₂ * (t - t₀)) - lam₂ * Real.exp (-lam₁ * (t - t₀))) /
          (lam₁ - lam₂)) := by
  rfl

theorem secondOrderMasterPhi_eq_iteratedKernel {lam₁ lam₂ : ℝ} (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0)
    (hne : lam₁ ≠ lam₂) (t₀ t : ℝ) :
    iteratedKernel [lam₁, lam₂] t₀ t = secondOrderMasterPhi lam₁ lam₂ t₀ t := by
  have hnd : ([lam₁, lam₂] : List ℝ).Nodup := by simp [hne]
  have hnz : ∀ x ∈ ([lam₁, lam₂] : List ℝ), x ≠ 0 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← distinctKernel_eq_iteratedKernel hnd hnz t₀ t, distinctKernel_def, secondOrderMasterPhi_def]
  simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
  rw [Fin.sum_univ_two]
  have h01 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h10 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [h01, h10, Finset.prod_singleton]
  change (lam₁ * lam₂)⁻¹ -
      (Real.exp (-lam₁ * (t - t₀)) / (lam₁ * (lam₂ - lam₁)) +
        Real.exp (-lam₂ * (t - t₀)) / (lam₂ * (lam₁ - lam₂))) =
    (1 / (lam₁ * lam₂)) *
      (1 - (lam₁ * Real.exp (-lam₂ * (t - t₀)) - lam₂ * Real.exp (-lam₁ * (t - t₀))) /
        (lam₁ - lam₂))
  have hsub : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h₁, h₂, hsub, hsub']; ring

private lemma tendsto_one_sub_exp_div (Δ : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x * Δ)) / x) (𝓝[≠] (0 : ℝ)) (𝓝 Δ) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x * Δ)) Δ 0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * Δ) (-Δ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const Δ
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Δ)) (-Δ * Real.exp (-0 * Δ)) 0 :=
      ((Real.hasDerivAt_exp (-0 * Δ)).comp 0 hlin).congr_deriv
        (mul_comm (Real.exp (-0 * Δ)) (-Δ))
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp using 1; simp
  refine hderiv.tendsto_slope_zero.congr fun x ↦ ?_
  simp [div_eq_inv_mul]

/-- Limit `λ₂ → 0` in the second-order master formula, together with the linear-in-`(t - t₀)`
upper bound for `t₀ ≤ t`. -/
theorem secondOrder_limit_lambda2_zero {lam₁ t₀ t ε : ℝ} (hlam₁ : 0 < lam₁) :
    Tendsto (fun lam₂ ↦ ε * secondOrderMasterPhi lam₁ lam₂ t₀ t)
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((ε / lam₁ ^ 2) * (Real.exp (-lam₁ * (t - t₀)) + lam₁ * (t - t₀) - 1))) ∧
      (0 ≤ ε → t₀ ≤ t →
        (ε / lam₁ ^ 2) * (Real.exp (-lam₁ * (t - t₀)) + lam₁ * (t - t₀) - 1) ≤
          ε * (t - t₀) / lam₁) := by
  set Δ := t - t₀
  have hne_lam₁ : ∀ᶠ lam₂ in 𝓝[≠] (0 : ℝ), lam₂ ≠ lam₁ :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlam₁.ne)
  have h_rewrite : ∀ᶠ lam₂ in 𝓝[≠] (0 : ℝ),
      ε * secondOrderMasterPhi lam₁ lam₂ t₀ t =
        (ε / (lam₁ * (lam₁ - lam₂))) *
          (lam₁ * ((1 - Real.exp (-lam₂ * Δ)) / lam₂) - (1 - Real.exp (-lam₁ * Δ))) := by
    filter_upwards [self_mem_nhdsWithin, hne_lam₁] with lam₂ (hl0 : lam₂ ≠ 0) (hl1 : lam₂ ≠ lam₁)
    rw [secondOrderMasterPhi_def]
    have hdiff : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hl1.symm
    change ε * ((1 / (lam₁ * lam₂)) *
        (1 - (lam₁ * Real.exp (-lam₂ * Δ) - lam₂ * Real.exp (-lam₁ * Δ)) / (lam₁ - lam₂))) = _
    field_simp [hlam₁.ne', hl0, hdiff]; ring
  have h_pref :
      Tendsto (fun lam₂ : ℝ ↦ ε / (lam₁ * (lam₁ - lam₂))) (𝓝[≠] (0 : ℝ)) (𝓝 (ε / lam₁ ^ 2)) := by
    have hne0 : lam₁ * (lam₁ - 0) ≠ 0 := by simp [hlam₁.ne']
    have hlim : Tendsto (fun lam₂ : ℝ ↦ ε / (lam₁ * (lam₁ - lam₂))) (𝓝 (0 : ℝ))
        (𝓝 (ε / (lam₁ * (lam₁ - 0)))) :=
      (continuousAt_const.div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id)) hne0).tendsto
    simpa [sub_zero, sq] using hlim.mono_left nhdsWithin_le_nhds
  have h_inner : Tendsto
      (fun lam₂ : ℝ ↦
        lam₁ * ((1 - Real.exp (-lam₂ * Δ)) / lam₂) - (1 - Real.exp (-lam₁ * Δ)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp (-lam₁ * Δ) + lam₁ * Δ - 1)) := by
    have hlim := ((tendsto_const_nhds (x := lam₁)).mul (tendsto_one_sub_exp_div Δ)).sub
      (tendsto_const_nhds (x := 1 - Real.exp (-lam₁ * Δ)))
    have heq_lim : lam₁ * Δ - (1 - Real.exp (-lam₁ * Δ)) =
        Real.exp (-lam₁ * Δ) + lam₁ * Δ - 1 := by ring
    exact heq_lim ▸ hlim
  refine ⟨(h_pref.mul h_inner).congr' (h_rewrite.mono fun x hx ↦ hx.symm), fun hε ht ↦ ?_⟩
  have hexp_le : Real.exp (-lam₁ * Δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
  have h1 : Real.exp (-lam₁ * Δ) + lam₁ * Δ - 1 ≤ lam₁ * Δ := by linarith
  calc
    (ε / lam₁ ^ 2) * (Real.exp (-lam₁ * Δ) + lam₁ * Δ - 1)
        ≤ (ε / lam₁ ^ 2) * (lam₁ * Δ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε * Δ / lam₁ := by field_simp [hlam₁.ne']

/-- Double limit `λ₁, λ₂ → 0` in the second-order master formula. -/
theorem secondOrder_limit_both_zero (t₀ t ε : ℝ) :
    Tendsto (fun lam₁ : ℝ ↦ (ε / lam₁ ^ 2) * (Real.exp (-lam₁ * (t - t₀)) + lam₁ * (t - t₀) - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (ε * (t - t₀) ^ 2 / 2)) := by
  set Δ := t - t₀
  set f : ℝ → ℝ := fun x ↦ Real.exp (-x * Δ) + x * Δ - 1
  set g : ℝ → ℝ := fun x ↦ x ^ 2
  set f' : ℝ → ℝ := fun x ↦ Δ * (1 - Real.exp (-x * Δ))
  set g' : ℝ → ℝ := fun x ↦ 2 * x
  have hf_deriv : ∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt f (f' x) x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hlin : HasDerivAt (fun y : ℝ ↦ -y * Δ) (-Δ) x := by
      simpa using ((hasDerivAt_id x).neg).mul_const Δ
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * Δ)) (-Δ * Real.exp (-x * Δ)) x :=
      ((Real.hasDerivAt_exp (-x * Δ)).comp x hlin).congr_deriv
        (mul_comm (Real.exp (-x * Δ)) (-Δ))
    have hmul : HasDerivAt (fun y : ℝ ↦ y * Δ) Δ x := by
      simpa using (hasDerivAt_id x).mul_const Δ
    convert (hexp.add hmul).sub_const 1 using 1
    simp only [f']; ring
  have hg_deriv : ∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt g (g' x) x :=
    Filter.Eventually.of_forall fun x ↦ by simpa [g', pow_one] using hasDerivAt_pow 2 x
  have hg'_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), g' x ≠ 0 :=
    Filter.eventually_of_mem (self_mem_nhdsWithin : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ)) fun x hx ↦
      mul_ne_zero two_ne_zero hx
  have hf0 : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hg0 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous g := continuous_pow 2
    simpa [g] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have h_ratio : Tendsto (fun x : ℝ ↦ f' x / g' x) (𝓝[≠] (0 : ℝ)) (𝓝 (Δ ^ 2 / 2)) := by
    have heq : ∀ x : ℝ, f' x / g' x = (Δ / 2) * ((1 - Real.exp (-x * Δ)) / x) := by
      intro x; simp only [f', g']; ring
    simp_rw [heq]
    have hlim := (tendsto_const_nhds (x := Δ / 2)).mul (tendsto_one_sub_exp_div Δ)
    simpa [sq, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hlim
  have hlhop := HasDerivAt.lhopital_zero_nhdsNE hf_deriv hg_deriv hg'_ne hf0 hg0 h_ratio
  have hmul : Tendsto (fun x : ℝ ↦ (ε / x ^ 2) * (Real.exp (-x * Δ) + x * Δ - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (ε * (Δ ^ 2 / 2))) := by
    refine ((tendsto_const_nhds (x := ε)).mul hlhop).congr'
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [f, g]; ring
  convert hmul using 2; ring

end SecondOrderAndAppendixA

section HigherOrderProposition

private noncomputable def iteratedIntegralOp : List ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], _, B, t => B t
  | lam :: lams, t₀, B, t =>
      Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * iteratedIntegralOp lams t₀ B τ

private lemma iteratedIntegralOp_const (lams : List ℝ) (t₀ ε t : ℝ) :
    iteratedIntegralOp lams t₀ (fun _ ↦ ε) t = ε * iteratedKernel lams t₀ t := by
  induction lams generalizing t with
  | nil => simp [iteratedIntegralOp]
  | cons lam lams ih =>
    simp only [iteratedIntegralOp, iteratedKernel_cons]
    have heq : (fun τ ↦ Real.exp (lam * τ) * iteratedIntegralOp lams t₀ (fun _ ↦ ε) τ) =
        fun τ ↦ ε * (Real.exp (lam * τ) * iteratedKernel lams t₀ τ) := by
      ext τ; rw [ih τ]; ring
    rw [heq, intervalIntegral.integral_const_mul]; ring

private lemma continuous_iteratedIntegralOp (lams : List ℝ) (t₀ : ℝ) {B : ℝ → ℝ}
    (hB : Continuous B) : Continuous (iteratedIntegralOp lams t₀ B) := by
  induction lams with
  | nil => exact hB
  | cons lam lams ih =>
    have hcont : Continuous (fun τ ↦ Real.exp (lam * τ) * iteratedIntegralOp lams t₀ B τ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ih
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) t₀)

private lemma iteratedIntegralOp_nonneg (lams : List ℝ) {t₀ : ℝ} {B : ℝ → ℝ}
    (hB : ∀ τ, t₀ ≤ τ → 0 ≤ B τ) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ iteratedIntegralOp lams t₀ B t := by
  induction lams generalizing t with
  | nil => exact hB t ht
  | cons lam lams ih =>
    simp only [iteratedIntegralOp]
    exact mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg ht fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (ih hτ.1))

private lemma cascadeOp_sub_norm_le_iteratedIntegralOp :
    ∀ (cs : List ℂ) {t₀ t : ℝ} (_ht : t₀ ≤ t) {u uStar : ℝ → ℂ} {B : ℝ → ℝ},
      ContDiff ℝ cs.length u →
      ContDiff ℝ cs.length uStar →
      (∀ k < cs.length, iteratedDeriv k u t₀ = iteratedDeriv k uStar t₀) →
      Continuous B →
      (∀ τ, t₀ ≤ τ → 0 ≤ B τ) →
      (cs = [] → ‖u t₀ - uStar t₀‖ ≤ B t₀) →
      (∀ τ ∈ Set.Ioc t₀ t, ‖cascadeOp cs u τ - cascadeOp cs uStar τ‖ ≤ B τ) →
      ∀ s ∈ Set.Icc t₀ t,
        ‖u s - uStar s‖ ≤ iteratedIntegralOp (cs.reverse.map Complex.re) t₀ B s := by
  intro cs
  induction cs with
  | nil =>
    intro t₀ t _ u uStar B _ _ _ _ _ hres₀ hres s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · simpa [iteratedIntegralOp] using hres₀ rfl
    · simpa [iteratedIntegralOp] using hres s ⟨hlt, hs.2⟩
  | cons c cs ih =>
    intro t₀ t ht u uStar B hu huStar hic hB_cont hB_nonneg _ hres s hs
    have hu_prev : ContDiff ℝ cs.length u := hu.of_le (by exact_mod_cast Nat.le_succ cs.length)
    have huStar_prev : ContDiff ℝ cs.length uStar :=
      huStar.of_le (by exact_mod_cast Nat.le_succ cs.length)
    set v := cascadeOp cs u
    set vStar := cascadeOp cs uStar
    have hv_c1 : ContDiff ℝ ((0 : ℕ) + 1) v :=
      contDiff_cascadeOp cs (by simpa [List.length_cons] using hu)
    have hvStar_c1 : ContDiff ℝ ((0 : ℕ) + 1) vStar :=
      contDiff_cascadeOp cs (by simpa [List.length_cons] using huStar)
    have hv_diff : Differentiable ℝ v := (contDiff_succ_iff_deriv.mp hv_c1).1
    have hvStar_diff : Differentiable ℝ vStar := (contDiff_succ_iff_deriv.mp hvStar_c1).1
    have hv_cont : Continuous v := hv_diff.continuous
    have hvStar_cont : Continuous vStar := hvStar_diff.continuous
    have hv_deriv_cont : Continuous (deriv v) := (contDiff_succ_iff_deriv.mp hv_c1).2.2.continuous
    have hvStar_deriv_cont : Continuous (deriv vStar) :=
      (contDiff_succ_iff_deriv.mp hvStar_c1).2.2.continuous
    have hvic : v t₀ = vStar t₀ := by
      rw [show v t₀ = diffOp ((cs.map (fun d ↦ Polynomial.X + Polynomial.C d)).prod) u t₀ from
          cascadeOp_eq_diffOp cs u hu_prev t₀,
        show vStar t₀ = diffOp ((cs.map (fun d ↦ Polynomial.X + Polynomial.C d)).prod) uStar t₀
          from cascadeOp_eq_diffOp cs uStar huStar_prev t₀,
        diffOp_def, diffOp_def, natDegree_list_map_X_add_C cs]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hic k (by simpa [List.length_cons] using Finset.mem_range.mp hk)]
    set B' : ℝ → ℝ := iteratedIntegralOp [c.re] t₀ B
    have hc_eq : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im c
    have hB'_bound : ∀ r ∈ Set.Icc t₀ t, ‖v r - vStar r‖ ≤ B' r := by
      intro r hr
      have hint_r : IntervalIntegrable
          (fun τ ↦ Complex.exp (((c.re * τ : ℝ) : ℂ) + Complex.I * ((c.im * τ : ℝ) : ℂ)) *
            (deriv v τ + ((c.re : ℂ) + Complex.I * (c.im : ℂ)) * v τ -
              (deriv vStar τ + ((c.re : ℂ) + Complex.I * (c.im : ℂ)) * vStar τ)))
          volume t₀ r := by
        have h1 : Continuous (fun τ : ℝ ↦
            Complex.exp (((c.re * τ : ℝ) : ℂ) + Complex.I * ((c.im * τ : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).add
              (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
        have h2 : Continuous (fun τ : ℝ ↦ deriv v τ + c * v τ - (deriv vStar τ + c * vStar τ)) :=
          (hv_deriv_cont.add (continuous_const.mul hv_cont)).sub
            (hvStar_deriv_cont.add (continuous_const.mul hvStar_cont))
        rw [← hc_eq] at h2
        exact (h1.mul h2).intervalIntegrable t₀ r
      have hB_int_r : IntervalIntegrable (fun τ ↦ Real.exp (c.re * τ) * B τ) volume t₀ r :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          hB_cont).intervalIntegrable t₀ r
      have hsub_r := norm_sub_le_integratingFactor_const hr.1 hv_cont.continuousOn
        hvStar_cont.continuousOn (fun τ _ ↦ (hv_diff τ).hasDerivAt)
        (fun τ _ ↦ (hvStar_diff τ).hasDerivAt) (fun τ _ ↦ rfl) hvic
        (fun τ hτ ↦ by
          simpa [hc_eq, v, vStar, cascadeOp_cons] using hres τ ⟨hτ.1, hτ.2.trans hr.2⟩)
        hint_r hB_int_r
      simpa [B', iteratedIntegralOp] using hsub_r
    have hih := ih ht hu_prev huStar_prev
      (fun k hk ↦ hic k (Nat.lt_succ_of_lt hk))
      (continuous_iteratedIntegralOp [c.re] t₀ hB_cont)
      (fun τ hτ ↦ iteratedIntegralOp_nonneg [c.re] hB_nonneg hτ)
      (fun hcs0 ↦ by simpa [v, vStar, hcs0] using hB'_bound t₀ (Set.left_mem_Icc.mpr ht))
      (fun τ hτ ↦ hB'_bound τ (Set.Ioc_subset_Icc_self hτ)) s hs
    have happend : ∀ (l : List ℝ) (a x : ℝ),
        iteratedIntegralOp (l ++ [a]) t₀ B x =
          iteratedIntegralOp l t₀ (iteratedIntegralOp [a] t₀ B) x := by
      intro l a
      induction l with
      | nil => intro _; rfl
      | cons d l ihl =>
        intro x; simp only [List.cons_append, iteratedIntegralOp]; congr 2; ext τ; rw [ihl τ]; rfl
    simpa [List.reverse_cons, List.map_append, happend] using hih

/-- General `n`-th order error bound: for any root factorization `p = ∏_{c ∈ cs} (X + C c)` with
`cs ≠ []`, if `‖diffOp p u - f‖ ≤ ε` on `(t₀, t]` and initial derivatives match up to order
`n - 1`, then `‖u t - u* t‖ ≤ ε * iteratedKernel (cs.map Complex.re) t₀ t`. -/
theorem higherOrder_abs_error_le_kernel {cs : List ℂ} (hcs : cs ≠ []) {t₀ t ε : ℝ} (ht : t₀ ≤ t)
    (hε : 0 ≤ ε) {u uStar f : ℝ → ℂ}
    (hu : ContDiff ℝ cs.length u) (huStar : ContDiff ℝ cs.length uStar)
    (hic : ∀ k < cs.length, iteratedDeriv k u t₀ = iteratedDeriv k uStar t₀)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      diffOp ((cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod) uStar τ = f τ)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖diffOp ((cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod) u τ - f τ‖ ≤ ε) :
    ‖u t - uStar t‖ ≤ ε * iteratedKernel (cs.map Complex.re) t₀ t := by
  have hres_cascade : ∀ τ ∈ Set.Ioc t₀ t, ‖cascadeOp cs u τ - cascadeOp cs uStar τ‖ ≤ ε := by
    rcases lt_or_eq_of_le ht with ht_lt | rfl
    · have hIoo : ∀ τ ∈ Set.Ioo t₀ t, ‖cascadeOp cs u τ - cascadeOp cs uStar τ‖ ≤ ε := by
        intro τ hτ
        rw [cascadeOp_eq_diffOp cs u hu τ, cascadeOp_eq_diffOp cs uStar huStar τ, hsol τ hτ]
        exact hres τ ⟨hτ.1, hτ.2.le⟩
      have hu0 : ContDiff ℝ (cs.length + (0 : ℕ)) u := by simpa using hu
      have huStar0 : ContDiff ℝ (cs.length + (0 : ℕ)) uStar := by simpa using huStar
      have hcont_norm : Continuous (fun τ ↦ ‖cascadeOp cs u τ - cascadeOp cs uStar τ‖) :=
        ((contDiff_cascadeOp cs hu0).continuous.sub
          (contDiff_cascadeOp cs huStar0).continuous).norm
      intro τ hτ
      rcases lt_or_eq_of_le hτ.2 with hτ_lt | rfl
      · exact hIoo τ ⟨hτ.1, hτ_lt⟩
      · exact le_of_tendsto (hcont_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht_lt) hIoo)
    · intro τ hτ; linarith [hτ.1, hτ.2]
  have hsub := cascadeOp_sub_norm_le_iteratedIntegralOp cs ht hu huStar hic continuous_const
    (fun _ _ ↦ hε) (fun h0 ↦ False.elim (hcs h0)) hres_cascade t (Set.right_mem_Icc.mpr ht)
  rw [iteratedIntegralOp_const, List.map_reverse, iteratedKernel_reverse] at hsub
  exact hsub

private lemma list_prod_filter_pos_eq (l : List ℝ) :
    (l.filter (0 < ·)).prod = ((l : Multiset ℝ).filter (fun r : ℝ ↦ 0 < r)).prod := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    rw [← Multiset.cons_coe]
    by_cases ha : 0 < a
    · simp only [decide_eq_true ha, ↓reduceIte, List.prod_cons,
        Multiset.filter_cons_of_pos (p := fun r : ℝ ↦ 0 < r) _ ha, Multiset.prod_cons, ih]
    · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte,
        Multiset.filter_cons_of_neg (p := fun r : ℝ ↦ 0 < r) _ ha, ih]

private lemma list_countP_zero_eq (l : List ℝ) :
    l.countP (· = 0) = (l : Multiset ℝ).countP (fun r : ℝ ↦ r = 0) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [← Multiset.cons_coe]
    by_cases ha : a = 0
    · simp only [decide_eq_true ha, ↓reduceIte,
        Multiset.countP_cons_of_pos (p := fun r : ℝ ↦ r = 0) _ ha, ih, add_comm]
    · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, add_zero,
        Multiset.countP_cons_of_neg (p := fun r : ℝ ↦ r = 0) _ ha, ih]

private lemma prod_filter_pos_re_eq_neg {cs : List ℂ} {p : ℂ[X]}
    (hcs : (cs : Multiset ℂ) = p.roots.map (-·)) :
    ((cs.map Complex.re).filter (0 < ·)).prod =
      ((p.roots.filter (fun z : ℂ ↦ z.re < 0)).map (fun z : ℂ ↦ -z.re)).prod := by
  classical
  rw [list_prod_filter_pos_eq, ← Multiset.map_coe, hcs]
  induction p.roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Complex.neg_re]
    by_cases hz : z.re < 0
    · have hz' : 0 < -z.re := neg_pos.mpr hz
      rw [Multiset.filter_cons_of_pos (p := fun r : ℝ ↦ 0 < r) _ hz',
        Multiset.filter_cons_of_pos (p := fun z : ℂ ↦ z.re < 0) _ hz,
        Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih]
    · have hz' : ¬(0 < -z.re) := by linarith
      rw [Multiset.filter_cons_of_neg (p := fun r : ℝ ↦ 0 < r) _ hz',
        Multiset.filter_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) _ hz, ih]

private lemma countP_zero_re_eq {cs : List ℂ} {p : ℂ[X]}
    (hcs : (cs : Multiset ℂ) = p.roots.map (-·)) :
    (cs.map Complex.re).countP (· = 0) = p.roots.countP (fun z : ℂ ↦ z.re = 0) := by
  classical
  rw [list_countP_zero_eq, ← Multiset.map_coe, hcs]
  induction p.roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Complex.neg_re]
    by_cases hz : z.re = 0
    · have hz' : -z.re = 0 := neg_eq_zero.mpr hz
      rw [Multiset.countP_cons_of_pos (p := fun r : ℝ ↦ r = 0) _ hz',
        Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ z.re = 0) _ hz, ih]
    · have hz' : -z.re ≠ 0 := neg_ne_zero.mpr hz
      rw [Multiset.countP_cons_of_neg (p := fun r : ℝ ↦ r = 0) _ hz',
        Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re = 0) _ hz, ih]

/-- Second-order master bound: when `0 < λ₁, λ₂`, `0 ≤ ε`, and `u, u*` match initial value and
first derivative at `t₀`, `‖u t - u* t‖ ≤ ε * iteratedKernel [λ₁, λ₂] t₀ t ≤ ε / (λ₁ * λ₂)`,
agreeing with `ε * secondOrderMasterPhi λ₁ λ₂ t₀ t` whenever `λ₁ ≠ λ₂`. -/
theorem secondOrder_bound_of_pos {t₀ t lam₁ ω₁ lam₂ ω₂ ε : ℝ} (ht : t₀ ≤ t)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hε : 0 ≤ ε) {u uStar f : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (huStar : ContDiff ℝ 2 uStar)
    (hic₀ : u t₀ = uStar t₀) (hic₁ : deriv u t₀ = deriv uStar t₀)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      let c₁ : ℂ := (lam₁ : ℂ) + Complex.I * (ω₁ : ℂ)
      let c₂ : ℂ := (lam₂ : ℂ) + Complex.I * (ω₂ : ℂ)
      deriv (fun x ↦ deriv uStar x + c₁ * uStar x) τ + c₂ * (deriv uStar τ + c₁ * uStar τ) = f τ)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      let c₁ : ℂ := (lam₁ : ℂ) + Complex.I * (ω₁ : ℂ)
      let c₂ : ℂ := (lam₂ : ℂ) + Complex.I * (ω₂ : ℂ)
      ‖deriv (fun x ↦ deriv u x + c₁ * u x) τ + c₂ * (deriv u τ + c₁ * u τ) - f τ‖ ≤ ε) :
    ‖u t - uStar t‖ ≤ ε * iteratedKernel [lam₁, lam₂] t₀ t ∧
      ε * iteratedKernel [lam₁, lam₂] t₀ t ≤ ε / (lam₁ * lam₂) ∧
      (lam₁ ≠ lam₂ → iteratedKernel [lam₁, lam₂] t₀ t = secondOrderMasterPhi lam₁ lam₂ t₀ t) := by
  classical
  set c₁ : ℂ := (lam₁ : ℂ) + Complex.I * (ω₁ : ℂ)
  set c₂ : ℂ := (lam₂ : ℂ) + Complex.I * (ω₂ : ℂ)
  set cs : List ℂ := [c₂, c₁]
  have hic : ∀ k < cs.length, iteratedDeriv k u t₀ = iteratedDeriv k uStar t₀ := by
    intro k hk; have hk2 : k < 2 := by simpa [cs] using hk
    interval_cases k
    · simpa using hic₀
    · simpa using hic₁
  have hcas_u : ∀ τ, diffOp ((cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod) u τ =
      deriv (fun x ↦ deriv u x + c₁ * u x) τ + c₂ * (deriv u τ + c₁ * u τ) := by
    intro τ; rw [← cascadeOp_eq_diffOp cs u (by simpa [cs] using hu) τ]; rfl
  have hcas_uStar : ∀ τ,
      diffOp ((cs.map (fun c ↦ Polynomial.X + Polynomial.C c)).prod) uStar τ =
        deriv (fun x ↦ deriv uStar x + c₁ * uStar x) τ + c₂ * (deriv uStar τ + c₁ * uStar τ) := by
    intro τ; rw [← cascadeOp_eq_diffOp cs uStar (by simpa [cs] using huStar) τ]; rfl
  have hkern := higherOrder_abs_error_le_kernel (cs := cs) (f := f) (by simp [cs]) ht hε
    (by simpa [cs] using hu) (by simpa [cs] using huStar) hic
    (fun τ hτ ↦ (hcas_uStar τ).trans (hsol τ hτ))
    (fun τ hτ ↦ by rw [hcas_u τ]; exact hres τ hτ)
  have hre_map : cs.map Complex.re = [lam₂, lam₁] := by simp [cs, c₁, c₂]
  rw [hre_map, iteratedKernel_swap lam₂ lam₁ [] t₀ t] at hkern
  have hnonneg : ∀ lam ∈ ([lam₁, lam₂] : List ℝ), 0 ≤ lam := by
    intro lam hlam; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlam
    rcases hlam with rfl | rfl <;> linarith
  have hle := iteratedKernel_le_of_nonneg [lam₁, lam₂] hnonneg ht
  have hzero : ([lam₁, lam₂] : List ℝ).countP (· = 0) = 0 := by simp [h₁.ne', h₂.ne']
  have hpos : (([lam₁, lam₂] : List ℝ).filter (0 < ·)).prod = lam₁ * lam₂ := by simp [h₁, h₂]
  rw [hzero, hpos] at hle
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at hle
  refine ⟨hkern, ?_, fun hne ↦ secondOrderMasterPhi_eq_iteratedKernel h₁.ne' h₂.ne' hne t₀ t⟩
  calc
    ε * iteratedKernel [lam₁, lam₂] t₀ t ≤ ε * (1 / (lam₁ * lam₂)) :=
      mul_le_mul_of_nonneg_left hle hε
    _ = ε / (lam₁ * lam₂) := by ring

/-- General `n`-th order pointwise error bound: when all characteristic roots `z` of
`charPolyOfCoeffs a` satisfy `z.re ≤ 0`, with `m` counting those with `z.re = 0` and
`posProd = ∏_{z.re < 0} (-z.re)`, `‖u t - u* t‖ ≤ ε * (t - t₀)^m / (m! * posProd)`. -/
theorem higherOrder_abs_error_le {n : ℕ} (hn : 0 < n) {t₀ t ε : ℝ} (ht : t₀ ≤ t)
    (hε : 0 ≤ ε) (a : Fin n → ℂ)
    (hroots : ∀ z ∈ (charPolyOfCoeffs a).roots, z.re ≤ 0)
    {u uStar f : ℝ → ℂ}
    (hu : ContDiff ℝ n u) (huStar : ContDiff ℝ n uStar)
    (hic : ∀ k < n, iteratedDeriv k u t₀ = iteratedDeriv k uStar t₀)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t, diffOp (charPolyOfCoeffs a) uStar τ = f τ)
    (hres : ∀ τ ∈ Set.Ioc t₀ t, ‖diffOp (charPolyOfCoeffs a) u τ - f τ‖ ≤ ε) :
    let m := (charPolyOfCoeffs a).roots.countP (fun z : ℂ ↦ z.re = 0)
    let posProd :=
      (((charPolyOfCoeffs a).roots.filter (fun z : ℂ ↦ z.re < 0)).map
        (fun z : ℂ ↦ -z.re)).prod
    ‖u t - uStar t‖ ≤ ε * (t - t₀) ^ m / ((m.factorial : ℝ) * posProd) := by
  classical
  obtain ⟨cs, hlen, hprod, hmset⟩ := exists_root_params_charPolyOfCoeffs a
  have hcs_ne : cs ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen; omega
  have hkern := higherOrder_abs_error_le_kernel (f := f) hcs_ne ht hε (by simpa [hlen] using hu)
    (by simpa [hlen] using huStar) (by simpa [hlen] using hic)
    (fun τ hτ ↦ by rw [← hprod]; exact hsol τ hτ)
    (fun τ hτ ↦ by rw [← hprod]; exact hres τ hτ)
  have hnonneg : ∀ r ∈ cs.map Complex.re, 0 ≤ r := by
    intro r hr; rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
    have hc_mset : c ∈ (cs : Multiset ℂ) := Multiset.mem_coe.mpr hc
    rw [hmset] at hc_mset
    rcases Multiset.mem_map.mp hc_mset with ⟨z, hz, rfl⟩
    exact neg_nonneg.mpr (hroots z hz)
  have hle := iteratedKernel_le_of_nonneg (cs.map Complex.re) hnonneg ht
  rw [countP_zero_re_eq hmset, prod_filter_pos_re_eq_neg hmset] at hle
  intro m posProd
  calc
    ‖u t - uStar t‖ ≤ ε * iteratedKernel (cs.map Complex.re) t₀ t := hkern
    _ ≤ ε * ((t - t₀) ^ m / ((m.factorial : ℝ) * posProd)) := mul_le_mul_of_nonneg_left hle hε
    _ = ε * (t - t₀) ^ m / ((m.factorial : ℝ) * posProd) := by ring

/-- General `n`-th order asymptotic error bound: when all characteristic roots `z` of
`charPolyOfCoeffs a` satisfy `z.re ≤ 0` and `m` counts those with `z.re = 0`,
`‖u t - u* t‖ = O(ε t^m)` as `t → ∞`. -/
theorem higherOrder_abs_error_isBigO {n : ℕ} (hn : 0 < n) {t₀ ε : ℝ} (hε : 0 ≤ ε)
    (a : Fin n → ℂ) (hroots : ∀ z ∈ (charPolyOfCoeffs a).roots, z.re ≤ 0)
    {u uStar f : ℝ → ℂ}
    (hu : ContDiff ℝ n u) (huStar : ContDiff ℝ n uStar)
    (hic : ∀ k < n, iteratedDeriv k u t₀ = iteratedDeriv k uStar t₀)
    (hsol : ∀ τ, t₀ < τ → diffOp (charPolyOfCoeffs a) uStar τ = f τ)
    (hres : ∀ τ, t₀ < τ → ‖diffOp (charPolyOfCoeffs a) u τ - f τ‖ ≤ ε) :
    let m := (charPolyOfCoeffs a).roots.countP (fun z : ℂ ↦ z.re = 0)
    (fun t ↦ ‖u t - uStar t‖) =O[atTop] (fun t ↦ ε * t ^ m) := by
  classical
  intro m
  set posProd :=
    (((charPolyOfCoeffs a).roots.filter (fun z : ℂ ↦ z.re < 0)).map
      (fun z : ℂ ↦ -z.re)).prod
  refine isBigO_atTop_mul_pow_of_le (t₀ := t₀) (K := 1 / ((m.factorial : ℝ) * posProd))
    hε fun t ht ↦ ?_
  have hle := higherOrder_abs_error_le hn ht hε a hroots hu huStar hic
    (fun τ hτ ↦ hsol τ hτ.1) (fun τ hτ ↦ hres τ hτ.1)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖u t - uStar t‖ ≤ ε * (t - t₀) ^ m / ((m.factorial : ℝ) * posProd) := hle
    _ = ε * (1 / ((m.factorial : ℝ) * posProd)) * (t - t₀) ^ m := by ring

end HigherOrderProposition

section HigherOrderWitness

private lemma hasDerivAt_exp_neg_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ)))
      (-c * Complex.exp (-c * (x : ℂ))) x := by
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  exact ((Complex.hasDerivAt_exp (-c * (x : ℂ))).comp x (hid.const_mul (-c))).congr_deriv (by ring)

/-- Non-vacuity witness on `u'' + 4 u' + 3 u = 0` (`λ₁ = 3, λ₂ = 1`): exact solution
`u*(t) = exp(-t) - exp(-3t)` and perturbed solution `u(t) = u*(t) + (2 + exp(-3t) - 3 exp(-t))/6`
with residual `1` and `‖u t - u*(t)‖ ≤ 1 / 3` for all `t ≥ 0`. -/
theorem higherOrder_secondOrder_witness (t : ℝ) (ht : 0 ≤ t) :
    let a : Fin 2 → ℂ := fun k ↦ if k = 0 then 3 else 4
    let uStar : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ)) - Complex.exp (-(3 : ℂ) * (x : ℂ))
    let u : ℝ → ℂ := fun x ↦
      uStar x + ((2 : ℂ) + Complex.exp (-(3 : ℂ) * (x : ℂ)) -
        (3 : ℂ) * Complex.exp (-(x : ℂ))) / 6
    u 0 = uStar 0 ∧ deriv u 0 = deriv uStar 0 ∧
      (∀ τ : ℝ, diffOp (charPolyOfCoeffs a) uStar τ = 0) ∧
      (∀ τ : ℝ, ‖diffOp (charPolyOfCoeffs a) u τ‖ = 1) ∧
      ‖u t - uStar t‖ ≤ 1 / 3 := by
  classical
  intro a uStar u
  set w : ℝ → ℂ := fun x ↦
    ((2 : ℂ) + Complex.exp (-(3 : ℂ) * (x : ℂ)) - (3 : ℂ) * Complex.exp (-(x : ℂ))) / 6
  have huStar_deriv1 : ∀ x : ℝ,
      HasDerivAt uStar (-Complex.exp (-(x : ℂ)) + 3 * Complex.exp (-(3 : ℂ) * (x : ℂ))) x := by
    intro x
    convert (hasDerivAt_exp_neg_mul 1 x).sub (hasDerivAt_exp_neg_mul 3 x) using 1
    · ext y; simp [uStar]
    · simp
  have huStar_d1 : deriv uStar = fun x : ℝ ↦
      -Complex.exp (-(x : ℂ)) + 3 * Complex.exp (-(3 : ℂ) * (x : ℂ)) :=
    funext fun x ↦ (huStar_deriv1 x).deriv
  have huStar_deriv2 : ∀ x : ℝ,
      HasDerivAt (deriv uStar)
        (Complex.exp (-(x : ℂ)) - 9 * Complex.exp (-(3 : ℂ) * (x : ℂ))) x := by
    intro x; rw [huStar_d1]
    convert (hasDerivAt_exp_neg_mul 1 x).neg.add ((hasDerivAt_exp_neg_mul 3 x).const_mul 3) using 1
    · ext y; simp
    · simp; ring
  have hw_deriv1 : ∀ x : ℝ,
      HasDerivAt w ((Complex.exp (-(x : ℂ)) - Complex.exp (-(3 : ℂ) * (x : ℂ))) / 2) x := by
    intro x
    have hnum := ((hasDerivAt_const x (2 : ℂ)).add (hasDerivAt_exp_neg_mul 3 x)).sub
      ((hasDerivAt_exp_neg_mul 1 x).const_mul 3)
    convert hnum.div_const 6 using 1
    · ext y; simp [w]
    · simp; ring
  have hw_d1 : deriv w = fun x : ℝ ↦
      (Complex.exp (-(x : ℂ)) - Complex.exp (-(3 : ℂ) * (x : ℂ))) / 2 :=
    funext fun x ↦ (hw_deriv1 x).deriv
  have hw_deriv2 : ∀ x : ℝ,
      HasDerivAt (deriv w)
        ((-Complex.exp (-(x : ℂ)) + 3 * Complex.exp (-(3 : ℂ) * (x : ℂ))) / 2) x := by
    intro x; rw [hw_d1]
    convert ((hasDerivAt_exp_neg_mul 1 x).sub (hasDerivAt_exp_neg_mul 3 x)).div_const 2 using 1
    · ext y; simp
    · simp
  have hu_d1 : deriv u = fun x ↦ deriv uStar x + deriv w x := funext fun x ↦ by
    change deriv (uStar + w) x = deriv uStar x + deriv w x
    rw [((huStar_deriv1 x).add (hw_deriv1 x)).deriv, (huStar_deriv1 x).deriv, (hw_deriv1 x).deriv]
  have hu_d2 : deriv (deriv u) = fun x ↦ deriv (deriv uStar) x + deriv (deriv w) x :=
    funext fun x ↦ by
      rw [hu_d1]
      change deriv (deriv uStar + deriv w) x = deriv (deriv uStar) x + deriv (deriv w) x
      rw [((huStar_deriv2 x).add (hw_deriv2 x)).deriv, (huStar_deriv2 x).deriv, (hw_deriv2 x).deriv]
  have hdiffOp_eq : ∀ (v : ℝ → ℂ) (τ : ℝ),
      diffOp (charPolyOfCoeffs a) v τ = deriv (deriv v) τ + 4 * deriv v τ + 3 * v τ := by
    intro v τ; rw [diffOp_charPolyOfCoeffs, Fin.sum_univ_two]
    simp [a, iteratedDeriv_succ, iteratedDeriv_zero]; ring
  have hsol_uStar : ∀ τ : ℝ, diffOp (charPolyOfCoeffs a) uStar τ = 0 := fun τ ↦ by
    rw [hdiffOp_eq, (huStar_deriv2 τ).deriv, huStar_d1]; dsimp only [uStar]; ring
  have hres_w : ∀ τ : ℝ, deriv (deriv w) τ + 4 * deriv w τ + 3 * w τ = 1 := fun τ ↦ by
    rw [(hw_deriv2 τ).deriv, hw_d1]; dsimp only [w]; ring
  have hres_u : ∀ τ : ℝ, diffOp (charPolyOfCoeffs a) u τ = 1 := fun τ ↦ by
    rw [hdiffOp_eq, hu_d2, hu_d1]
    have hs : deriv (deriv uStar) τ + 4 * deriv uStar τ + 3 * uStar τ = 0 := by
      simpa [hdiffOp_eq] using hsol_uStar τ
    calc
      (deriv (deriv uStar) τ + deriv (deriv w) τ) +
          4 * (deriv uStar τ + deriv w τ) + 3 * (uStar τ + w τ)
          = (deriv (deriv uStar) τ + 4 * deriv uStar τ + 3 * uStar τ) +
              (deriv (deriv w) τ + 4 * deriv w τ + 3 * w τ) := by ring
      _ = 1 := by rw [hs, hres_w τ, zero_add]
  have hw'0 : deriv w 0 = 0 := by simp [hw_d1]
  refine ⟨by dsimp only [u]; simp; ring, by simp [hu_d1, hw'0], hsol_uStar,
    fun τ ↦ by rw [hres_u τ]; simp, ?_⟩
  have hpoly : charPolyOfCoeffs a =
      (Polynomial.X - Polynomial.C (-3 : ℂ)) * (Polynomial.X - Polynomial.C (-1 : ℂ)) := by
    rw [charPolyOfCoeffs_def, Fin.sum_univ_two]
    simp only [a, Fin.isValue, ↓reduceIte, Fin.val_zero, pow_zero, mul_one, one_ne_zero,
      Fin.val_one, pow_one, map_ofNat, map_neg, map_one, sub_neg_eq_add]
    ring_nf
  have hroots_eq : (charPolyOfCoeffs a).roots = {-3, -1} := by
    rw [hpoly]
    have hmul : (({(-3 : ℂ), (-1 : ℂ)} : Multiset ℂ).map
        (fun r ↦ Polynomial.X - Polynomial.C r)).prod =
        (Polynomial.X - Polynomial.C (-3 : ℂ)) * (Polynomial.X - Polynomial.C (-1 : ℂ)) := by
      simp [Multiset.insert_eq_cons]
    rw [← hmul, Polynomial.roots_multiset_prod_X_sub_C]
  have hroots_nonpos : ∀ z ∈ (charPolyOfCoeffs a).roots, z.re ≤ 0 := by
    intro z hz; rw [hroots_eq, Multiset.insert_eq_cons] at hz
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num
  have hofReal : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hexpC : ContDiff ℝ ⊤ Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ
  have hexp1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) := hexpC.comp hofReal.neg
  have hexp3 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.exp (-(3 : ℂ) * (x : ℂ))) :=
    hexpC.comp (contDiff_const.mul hofReal)
  have huStar_c2 : ContDiff ℝ 2 uStar := (hexp1.sub hexp3).of_le le_top
  have hw_c2 : ContDiff ℝ 2 w :=
    (((contDiff_const.add hexp3).sub (contDiff_const.mul hexp1)).div_const 6).of_le le_top
  have hic : ∀ k < 2, iteratedDeriv k u 0 = iteratedDeriv k uStar 0 := by
    intro k hk; interval_cases k
    · simp [u]; ring
    · simp [iteratedDeriv_one, hu_d1, hw'0]
  have hbound := higherOrder_abs_error_le (n := 2) (by norm_num) ht (by norm_num : (0 : ℝ) ≤ 1) a
    hroots_nonpos (huStar_c2.add hw_c2) huStar_c2 hic (fun τ _ ↦ hsol_uStar τ)
    (fun τ _ ↦ by rw [hres_u τ]; simp)
  have hm0 : (charPolyOfCoeffs a).roots.countP (fun z : ℂ ↦ z.re = 0) = 0 := by
    rw [hroots_eq, Multiset.insert_eq_cons,
      Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re = 0) _ (by norm_num)]
    change Multiset.countP (fun z : ℂ ↦ z.re = 0) (-1 ::ₘ 0) = 0
    rw [Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re = 0) _ (by norm_num),
      Multiset.countP_zero]
  have hpos3 : (((charPolyOfCoeffs a).roots.filter (fun z : ℂ ↦ z.re < 0)).map
      (fun z : ℂ ↦ -z.re)).prod = 3 := by
    rw [hroots_eq, Multiset.insert_eq_cons,
      Multiset.filter_cons_of_pos (p := fun z : ℂ ↦ z.re < 0) _ (by norm_num)]
    change (Multiset.map (fun z : ℂ ↦ -z.re)
      (-3 ::ₘ Multiset.filter (fun z : ℂ ↦ z.re < 0) (-1 ::ₘ 0))).prod = 3
    rw [Multiset.filter_cons_of_pos (p := fun z : ℂ ↦ z.re < 0) _ (by norm_num),
      Multiset.filter_zero, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
      Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero]; norm_num
  simpa [u, w, hm0, hpos3] using hbound
end HigherOrderWitness
end Papers.arxiv_2207_01114
