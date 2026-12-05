module

public import Papers.arxiv_2206_08314.HighOrderOperator
public import Papers.arxiv_2206_08314.IterationAndJets

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Local Existence for Higher-Order Nonlinear Cauchy–Riemann Systems (`arXiv:2206.08314v1`)

This module completes the formalization of Yifei Pan's paper *On local existence of solutions for
nonlinear systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`)
under standard Lean axioms:

- **Wirtinger monomials, initial-value polynomials, and Taylor subtraction**: smoothness and exact
  iterated Wirtinger derivative formulas for `z ↦ z^a * conj z^b`, the degree `< m` initial-value
  polynomial `initialPoly`, and the origin-vanishing Taylor subtraction `taylorSub`.
- **Section 4.2**: the integral operators `omegaOp` (`ω`) and `thetaOp` (`Θ`) on
  `B(R) = [C_0^{m+α}(D_R)]^n`, satisfying `∂^μ ∂̄^ν (Θ f) = a(·, jetEval f)` on `D_R` together with
  contraction and uniform norm estimates.
- **Section 5.1**: local existence of infinitely many `C_0^{m+α}(D_R)` solutions for zero initial
  values (`theorem_1_1_zero_initial`) via homogeneous degree-`m` kernel perturbations `psiFamily`
  and Picard iteration (`lemma_4_1_iteration`).
- **Section 5.2 & Theorem 1.1**: polynomial-shift regularity (`isRhsC1Alpha_shift`) and local
  existence of infinitely many `C^{m+α}(D_R)` solutions for arbitrary initial jets at the origin
  (`theorem_1_1_local_existence`, `theorem_1_1_local_existence_on_disk`).
- **Corollary 1.2**: first-order nonlinear `∂̄ u = a(z, u)` systems with `u(0) = c`
  (`corollary_1_2_first_order`), together with a concrete nonlinear non-vacuity check
  (`nonvacuity_dbar_sq_example`).

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Theorem 1.1 and Corollary 1.2
  (lines 88–115), Section 4.2 (lines 596–627), and Section 5 (lines 771–795).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate

/-! ### 1. Wirtinger Monomials, Initial-Value Polynomials, and Taylor Subtraction -/

section MonomialsAndTaylor

/-- Every Wirtinger monomial `z ↦ z ^ a * conj z ^ b` is globally `C^∞` (real-analytic) over `ℝ`. -/
theorem contDiff_pow_mul_conj_pow (a b : ℕ) :
    ContDiff ℝ ⊤ (fun z : ℂ ↦ z ^ a * conj z ^ b) :=
  (contDiff_id.pow a).mul ((Complex.conjCLE.contDiff).pow b)

/-- First holomorphic and conjugate Wirtinger derivatives of `z ↦ z ^ a * conj z ^ b`. -/
private lemma wirtingerDerivOn_and_conj_pow_mul_conj_pow {s : Set ℂ} (hs : UniqueDiffOn ℝ s)
    (a b : ℕ) {z : ℂ} (hz : z ∈ s) :
    wirtingerDerivOn s (fun w : ℂ ↦ w ^ a * conj w ^ b) z =
        (a : ℂ) * z ^ (a - 1) * conj z ^ b ∧
      conjWirtingerDerivOn s (fun w : ℂ ↦ w ^ a * conj w ^ b) z =
        (b : ℂ) * z ^ a * conj z ^ (b - 1) := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ w ^ a)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((a : ℂ) * z ^ (a - 1))).restrictScalars ℝ)
      z := (hasDerivAt_pow a z).hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun w : ℂ ↦ conj w ^ b)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((b : ℂ) * conj z ^ (b - 1))).restrictScalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap) z :=
    ((hasDerivAt_pow b (conj z)).hasFDerivAt.restrictScalars ℝ).comp z Complex.conjCLE.hasFDerivAt
  have hmul : HasFDerivAt (fun w : ℂ ↦ w ^ a * conj w ^ b)
      (z ^ a • (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          ((b : ℂ) * conj z ^ (b - 1))).restrictScalars ℝ).comp
          Complex.conjCLE.toContinuousLinearMap) +
        conj z ^ b • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          ((a : ℂ) * z ^ (a - 1))).restrictScalars ℝ)) z := h1.mul h2
  have hL (v : ℂ) : fderivWithin ℝ (fun w : ℂ ↦ w ^ a * conj w ^ b) s z v =
      z ^ a * (conj v * ((b : ℂ) * conj z ^ (b - 1))) +
      conj z ^ b * (v * ((a : ℂ) * z ^ (a - 1))) := by
    rw [hmul.hasFDerivWithinAt.fderivWithin (hs z hz)]
    simp [add_apply, smul_apply, smul_eq_mul]
  constructor
  · rw [wirtingerDerivOn_apply, hL 1, hL Complex.I]
    simp only [map_one, Complex.conj_I, one_mul]
    linear_combination (2 : ℂ)⁻¹ * (z ^ a * ((b : ℂ) * conj z ^ (b - 1)) -
      conj z ^ b * ((a : ℂ) * z ^ (a - 1))) * Complex.I_sq
  · rw [conjWirtingerDerivOn_apply, hL 1, hL Complex.I]
    simp only [map_one, Complex.conj_I, one_mul]
    linear_combination (2 : ℂ)⁻¹ * (-(z ^ a * ((b : ℂ) * conj z ^ (b - 1))) +
      conj z ^ b * ((a : ℂ) * z ^ (a - 1))) * Complex.I_sq

/-- Exact iterated Wirtinger derivative of `z ↦ z ^ a * conj z ^ b` on any `UniqueDiffOn` set `s`
(in falling-factorial form). -/
theorem wirtingerIter_pow_mul_conj_pow_on {s : Set ℂ} (hs : UniqueDiffOn ℝ s) (i j a b : ℕ)
    {z : ℂ} (hz : z ∈ s) :
    wirtingerIter s i j (fun w : ℂ ↦ w ^ a * conj w ^ b) z =
      (a.descFactorial i : ℂ) * (b.descFactorial j : ℂ) * z ^ (a - i) * conj z ^ (b - j) := by
  induction i generalizing z with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
    induction j generalizing z with
    | zero => simp [wirtingerIter_zero_zero]
    | succ j ih =>
      have heq : EqOn (wirtingerIter s 0 j (fun w : ℂ ↦ w ^ a * conj w ^ b))
          ((b.descFactorial j : ℂ) • fun w : ℂ ↦ w ^ a * conj w ^ (b - j)) s := fun w hw ↦ by
        simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using ih hw
      rw [wirtingerIter_zero_succ, conjWirtingerDerivOn_congr heq hz,
        conjWirtingerDerivOn_smul_complex hs (b.descFactorial j : ℂ)
          ((contDiff_pow_mul_conj_pow a (b - j)).differentiable (by simp)).differentiableOn hz,
        Pi.smul_apply, smul_eq_mul,
        (wirtingerDerivOn_and_conj_pow_mul_conj_pow hs a (b - j) hz).2,
        Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
      ring
  | succ i ih =>
    have heq : EqOn (wirtingerIter s i j (fun w : ℂ ↦ w ^ a * conj w ^ b))
        (((a.descFactorial i : ℂ) * (b.descFactorial j : ℂ)) •
          fun w : ℂ ↦ w ^ (a - i) * conj w ^ (b - j)) s := fun w hw ↦ by
      simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using ih hw
    rw [wirtingerIter_succ_left, wirtingerDerivOn_congr heq hz,
      wirtingerDerivOn_smul_complex hs ((a.descFactorial i : ℂ) * (b.descFactorial j : ℂ))
        ((contDiff_pow_mul_conj_pow (a - i) (b - j)).differentiable (by simp)).differentiableOn hz,
      Pi.smul_apply, smul_eq_mul,
      (wirtingerDerivOn_and_conj_pow_mul_conj_pow hs (a - i) (b - j) hz).1,
      Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring

/-- Piecewise iterated Wirtinger derivative of `z ↦ z ^ a * conj z ^ b` on a `UniqueDiffOn` set. -/
theorem wirtingerIter_pow_mul_conj_pow_ite {s : Set ℂ} (hs : UniqueDiffOn ℝ s) (i j a b : ℕ)
    {z : ℂ} (hz : z ∈ s) :
    wirtingerIter s i j (fun w : ℂ ↦ w ^ a * conj w ^ b) z =
      if i ≤ a ∧ j ≤ b then
        (a.descFactorial i : ℂ) * (b.descFactorial j : ℂ) * z ^ (a - i) * conj z ^ (b - j)
      else 0 := by
  rw [wirtingerIter_pow_mul_conj_pow_on hs i j a b hz]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with hi | hj
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hi)]; simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hj)]; simp

/-- Iterated Wirtinger derivative of `z ↦ z ^ a * conj z ^ b` on `closedBall 0 R` (`0 < R`). -/
theorem wirtingerIter_pow_mul_conj_pow_closedBall {R : ℝ} (hR : 0 < R) (i j a b : ℕ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    wirtingerIter (closedBall (0 : ℂ) R) i j (fun w : ℂ ↦ w ^ a * conj w ^ b) z =
      if i ≤ a ∧ j ≤ b then
        (a.descFactorial i : ℂ) * (b.descFactorial j : ℂ) * z ^ (a - i) * conj z ^ (b - j)
      else 0 :=
  wirtingerIter_pow_mul_conj_pow_ite (uniqueDiffOn_closedBall_zero hR) i j a b hz

/-- Iterated Wirtinger derivative of `z ↦ z ^ a * conj z ^ b` on `Set.univ`. -/
theorem wirtingerIter_pow_mul_conj_pow_univ (i j a b : ℕ) (z : ℂ) :
    wirtingerIter Set.univ i j (fun w : ℂ ↦ w ^ a * conj w ^ b) z =
      if i ≤ a ∧ j ≤ b then
        (a.descFactorial i : ℂ) * (b.descFactorial j : ℂ) * z ^ (a - i) * conj z ^ (b - j)
      else 0 :=
  wirtingerIter_pow_mul_conj_pow_ite uniqueDiffOn_univ i j a b (mem_univ z)

/-- Every Wirtinger derivative of order strictly greater than `a + b` annihilates `z^a z̄^b`. -/
theorem wirtingerIter_pow_mul_conj_pow_eq_zero_of_lt {s : Set ℂ} (hs : UniqueDiffOn ℝ s)
    {i j a b : ℕ} (hdeg : a + b < i + j) {z : ℂ} (hz : z ∈ s) :
    wirtingerIter s i j (fun w : ℂ ↦ w ^ a * conj w ^ b) z = 0 := by
  rw [wirtingerIter_pow_mul_conj_pow_ite hs i j a b hz]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- At `0 ∈ s`, `∂^i ∂̄^j (z^a z̄^b)(0) = a! b!` if `(i, j) = (a, b)` and `0` otherwise. -/
theorem wirtingerIter_pow_mul_conj_pow_at_zero {s : Set ℂ} (hs : UniqueDiffOn ℝ s)
    (h0 : (0 : ℂ) ∈ s) (i j a b : ℕ) :
    wirtingerIter s i j (fun w : ℂ ↦ w ^ a * conj w ^ b) 0 =
      if i = a ∧ j = b then (a.factorial : ℂ) * (b.factorial : ℂ) else 0 := by
  rw [wirtingerIter_pow_mul_conj_pow_ite hs i j a b h0]
  split_ifs with h1 h2 h2
  · rcases h2 with ⟨rfl, rfl⟩; simp [Nat.descFactorial_self]
  · rcases not_and_or.mp h2 with hi | hj
    · simp [zero_pow (show a - i ≠ 0 by omega)]
    · simp [zero_pow (show b - j ≠ 0 by omega)]
  · exfalso; exact h1 ⟨h2.1.le, h2.2.le⟩
  · rfl

/-- Linearity of `wirtingerIter` over finite sums on a `UniqueDiffOn` set `s`. -/
theorem wirtingerIter_finset_sum {ι : Type*} {s : Set ℂ} (hs : UniqueDiffOn ℝ s)
    (t : Finset ι) (i j : ℕ) (g : ι → ℂ → ℂ)
    (hg : ∀ a ∈ t, ContDiffOn ℝ (i + j : ℕ) (g a) s) :
    EqOn (wirtingerIter s i j (fun z ↦ ∑ a ∈ t, g a z))
      (fun z ↦ ∑ a ∈ t, wirtingerIter s i j (g a) z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => intro z _; simp [show (fun _ : ℂ ↦ (0 : ℂ)) = (0 : ℂ → ℂ) from rfl]
  | insert a t ha ih =>
    intro z hz
    have hfun : (fun w ↦ ∑ x ∈ insert a t, g x w) = g a + fun w ↦ ∑ x ∈ t, g x w := by
      ext w; simp [Finset.sum_insert ha]
    have hsum_cd : ContDiffOn ℝ (i + j : ℕ) (fun w ↦ ∑ x ∈ t, g x w) s :=
      ContDiffOn.sum fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    rw [hfun, wirtingerIter_add hs (hg a (Finset.mem_insert_self a t)) hsum_cd hz, Pi.add_apply,
      ih (fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)) hz]
    dsimp only; rw [Finset.sum_insert ha]

/-- Additivity of `IsDiskCkAlpha m α R` for `0 < R`. -/
theorem isDiskCkAlpha_add {m : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : IsDiskCkAlpha m α R f) (hg : IsDiskCkAlpha m α R g) :
    IsDiskCkAlpha m α R (f + g) := by
  rcases isDiskCkAlpha_iff.mp hf with ⟨hcdf, hholf⟩
  rcases isDiskCkAlpha_iff.mp hg with ⟨hcdg, hholg⟩
  refine isDiskCkAlpha_iff.mpr ⟨hcdf.add hcdg, fun i j hij ↦ ?_⟩
  have hcdf' : ContDiffOn ℝ (i + j : ℕ) f (closedBall (0 : ℂ) R) := by rwa [hij]
  have hcdg' : ContDiffOn ℝ (i + j : ℕ) g (closedBall (0 : ℂ) R) := by rwa [hij]
  have heq := wirtingerIter_add (uniqueDiffOn_closedBall_zero hR) hcdf' hcdg'
  have hadd : MemHolder α ((closedBall (0 : ℂ) R).domRestrict
      (wirtingerIter (closedBall (0 : ℂ) R) i j f +
        wirtingerIter (closedBall (0 : ℂ) R) i j g)) :=
    (hholf i j hij).add (hholg i j hij)
  exact (memHolder_domRestrict_congr heq).mpr hadd

/-- Congruence of `IsDiskCkAlpha m α R` under agreement on `closedBall 0 R`. -/
theorem isDiskCkAlpha_congr {m : ℕ} {α : ℝ≥0} {R : ℝ} {f g : ℂ → ℂ}
    (hfg : EqOn f g (closedBall (0 : ℂ) R)) (hg : IsDiskCkAlpha m α R g) :
    IsDiskCkAlpha m α R f := by
  rcases isDiskCkAlpha_iff.mp hg with ⟨hcdg, hholg⟩
  exact isDiskCkAlpha_iff.mpr ⟨hcdg.congr hfg, fun i j hij ↦
    (memHolder_domRestrict_congr (wirtingerIter_congr hfg)).mpr (hholg i j hij)⟩

/-- Initial-value polynomial of degree `< m` matching prescribed derivatives `c i j hij` at `0`
(Section 5.2, `main.tex:788`). -/
noncomputable def initialPoly (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ))
    (z : ℂ) (r : Fin n) : ℂ :=
  ∑ p : Fin m, ∑ i : Fin (p.1 + 1),
    (((i.1.factorial : ℂ) * ((p.1 - i.1).factorial : ℂ))⁻¹ *
      c i.1 (p.1 - i.1) (by omega) r) * (z ^ i.1 * conj z ^ (p.1 - i.1))

/-- Unapplied defining equation for `initialPoly`. -/
theorem initialPoly_def (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) :
    initialPoly m n c = fun z r ↦
      ∑ p : Fin m, ∑ i : Fin (p.1 + 1),
        (((i.1.factorial : ℂ) * ((p.1 - i.1).factorial : ℂ))⁻¹ *
          c i.1 (p.1 - i.1) (by omega) r) * (z ^ i.1 * conj z ^ (p.1 - i.1)) := by rfl

/-- Evaluation formula for `initialPoly`. -/
@[simp]
theorem initialPoly_apply (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ))
    (z : ℂ) (r : Fin n) :
    initialPoly m n c z r =
      ∑ p : Fin m, ∑ i : Fin (p.1 + 1),
        (((i.1.factorial : ℂ) * ((p.1 - i.1).factorial : ℂ))⁻¹ *
          c i.1 (p.1 - i.1) (by omega) r) * (z ^ i.1 * conj z ^ (p.1 - i.1)) := by rfl

/-- Componentwise smoothness of `initialPoly`. -/
theorem contDiff_initialPoly_comp (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ))
    (r : Fin n) : ContDiff ℝ ⊤ (fun z : ℂ ↦ initialPoly m n c z r) := by
  simp_rw [initialPoly_apply]
  exact ContDiff.sum fun p _ ↦ ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_pow_mul_conj_pow i.1 (p.1 - i.1))

/-- Global smoothness of `initialPoly`. -/
theorem contDiff_initialPoly (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) :
    ContDiff ℝ ⊤ (initialPoly m n c) :=
  contDiff_pi.mpr fun r ↦ contDiff_initialPoly_comp m n c r

/-- Explicit expansion of `wirtingerIter s i j (initialPoly · r)` on any `UniqueDiffOn` set `s`. -/
private lemma wirtingerIter_initialPoly_on {s : Set ℂ} (hs : UniqueDiffOn ℝ s)
    (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) (i j : ℕ) (r : Fin n)
    {z : ℂ} (hz : z ∈ s) :
    wirtingerIter s i j (fun w ↦ initialPoly m n c w r) z =
      ∑ p : Fin m, ∑ k : Fin (p.1 + 1),
        (((k.1.factorial : ℂ) * ((p.1 - k.1).factorial : ℂ))⁻¹ *
          c k.1 (p.1 - k.1) (by omega) r) *
          wirtingerIter s i j (fun w ↦ w ^ k.1 * conj w ^ (p.1 - k.1)) z := by
  have hfun : (fun w ↦ initialPoly m n c w r) = fun w ↦ ∑ p : Fin m, ∑ k : Fin (p.1 + 1),
      (((k.1.factorial : ℂ) * ((p.1 - k.1).factorial : ℂ))⁻¹ *
        c k.1 (p.1 - k.1) (by omega) r) * (w ^ k.1 * conj w ^ (p.1 - k.1)) := by
    ext w; simp [initialPoly_apply]
  rw [hfun, wirtingerIter_finset_sum hs Finset.univ i j _ (fun p _ ↦
    ContDiffOn.sum fun k _ ↦
      (contDiff_const.mul (contDiff_pow_mul_conj_pow k.1 (p.1 - k.1))).contDiffOn.of_le le_top) hz]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [wirtingerIter_finset_sum hs Finset.univ i j _ (fun k _ ↦
    (contDiff_const.mul (contDiff_pow_mul_conj_pow k.1 (p.1 - k.1))).contDiffOn.of_le le_top) hz]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set coeff : ℂ := ((k.1.factorial : ℂ) * ((p.1 - k.1).factorial : ℂ))⁻¹ *
    c k.1 (p.1 - k.1) (by omega) r
  have hsm := wirtingerIter_smul_complex hs coeff (i := i) (j := j)
    ((contDiff_pow_mul_conj_pow k.1 (p.1 - k.1)).contDiffOn.of_le le_top) hz
  exact hsm

/-- Prescribed initial derivatives at the origin: `∂^i ∂̄^j (initialPoly m n c · r) 0 = c i j hij r`
for `i + j < m` (`0 < R`). -/
theorem wirtingerIter_initialPoly_at_zero {R : ℝ} (hR : 0 < R)
    (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ))
    {i j : ℕ} (hij : i + j < m) (r : Fin n) :
    wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ initialPoly m n c w r) 0 =
      c i j hij r := by
  have hs := uniqueDiffOn_closedBall_zero hR
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  rw [wirtingerIter_initialPoly_on hs m n c i j r h0, Finset.sum_eq_single (⟨i + j, hij⟩ : Fin m)]
  · rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (i + j + 1))]
    · rw [wirtingerIter_pow_mul_conj_pow_at_zero hs h0 i j i (i + j - i)]
      have hj : i + j - i = j := by omega
      have hne : (i.factorial : ℂ) * (j.factorial : ℂ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
      simp only [hj, and_self, ↓reduceIte]
      rw [mul_assoc, mul_comm (c i j hij r), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    · intro k _ hk
      rw [wirtingerIter_pow_mul_conj_pow_at_zero hs h0 i j k.1 (i + j - k.1)]
      have hne : ¬(i = k.1 ∧ j = i + j - k.1) := fun h ↦ hk (Fin.ext h.1.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro p _ hp
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [wirtingerIter_pow_mul_conj_pow_at_zero hs h0 i j k.1 (p.1 - k.1)]
    have hk_le : k.1 ≤ p.1 := Nat.lt_succ_iff.mp k.2
    have hne : ¬(i = k.1 ∧ j = p.1 - k.1) := fun h ↦ hp (Fin.ext (show p.1 = i + j by omega))
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- All `m`-th order Wirtinger derivatives of `initialPoly m n c` vanish on `closedBall 0 R`. -/
theorem wirtingerIter_initialPoly_top {R : ℝ} (hR : 0 < R)
    (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ))
    {i j : ℕ} (hij : i + j = m) (r : Fin n) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ initialPoly m n c w r) z = 0 := by
  have hs := uniqueDiffOn_closedBall_zero hR
  rw [wirtingerIter_initialPoly_on hs m n c i j r hz]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  have hk_le : k.1 ≤ p.1 := Nat.lt_succ_iff.mp k.2
  have hp_lt : p.1 < m := p.2
  rw [wirtingerIter_pow_mul_conj_pow_eq_zero_of_lt hs (by omega) hz, mul_zero]

/-- `initialPoly m n c · r` belongs to `C^{m+α}(D_R)` for `0 < R`. -/
theorem isDiskCkAlpha_initialPoly {R : ℝ} (hR : 0 < R) (m n : ℕ) (α : ℝ≥0)
    (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) (r : Fin n) :
    IsDiskCkAlpha m α R (fun z ↦ initialPoly m n c z r) :=
  isDiskCkAlpha_iff.mpr
    ⟨(contDiff_initialPoly_comp m n c r).contDiffOn.of_le le_top, fun _ _ hij ↦
      (memHolder_domRestrict_congr (fun _ hz ↦
        wirtingerIter_initialPoly_top hR m n c hij r hz)).mpr memHolder_zero⟩

/-- On `closedBall 0 R`, `jetEval` of `initialPoly` within `closedBall 0 R` agrees with
its global `jetEval` within `Set.univ`. -/
theorem jetEval_initialPoly_closedBall_eq_univ {R : ℝ} (hR : 0 < R)
    (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    jetEval (closedBall (0 : ℂ) R) m n (initialPoly m n c) z =
      jetEval Set.univ m n (initialPoly m n c) z := by
  ext p r i
  simp only [jetEval_apply]
  rw [wirtingerIter_initialPoly_on (uniqueDiffOn_closedBall_zero hR) m n c i.1 (p.1 - i.1) r hz,
    wirtingerIter_initialPoly_on uniqueDiffOn_univ m n c i.1 (p.1 - i.1) r (mem_univ z)]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wirtingerIter_pow_mul_conj_pow_on (uniqueDiffOn_closedBall_zero hR) _ _ _ _ hz,
    wirtingerIter_pow_mul_conj_pow_on uniqueDiffOn_univ _ _ _ _ (mem_univ z)]

/-- Global smoothness of `z ↦ jetEval Set.univ m n (initialPoly m n c) z`. -/
theorem contDiff_jetEval_initialPoly (m n : ℕ) (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) :
    ContDiff ℝ ⊤ (jetEval Set.univ m n (initialPoly m n c)) := by
  refine contDiff_pi.mpr fun p ↦ contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun i ↦ ?_
  have hfun : (fun z : ℂ ↦ jetEval Set.univ m n (initialPoly m n c) z p r i) =
      fun z : ℂ ↦ ∑ q : Fin m, ∑ k : Fin (q.1 + 1),
        ((((k.1.factorial : ℂ) * ((q.1 - k.1).factorial : ℂ))⁻¹ *
          c k.1 (q.1 - k.1) (by omega) r) *
          ((k.1.descFactorial i.1 : ℂ) * ((q.1 - k.1).descFactorial (p.1 - i.1) : ℂ))) *
          (z ^ (k.1 - i.1) * conj z ^ ((q.1 - k.1) - (p.1 - i.1))) := by
    ext z; simp only [jetEval_apply]
    rw [wirtingerIter_initialPoly_on uniqueDiffOn_univ m n c i.1 (p.1 - i.1) r (mem_univ z)]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wirtingerIter_pow_mul_conj_pow_on uniqueDiffOn_univ _ _ _ _ (mem_univ z)]; ring
  rw [hfun]
  exact ContDiff.sum fun q _ ↦ ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_pow_mul_conj_pow _ _)

/-- Subtraction of the degree `m - 1` Wirtinger Taylor polynomial at `0`:
`taylorSub m R f z = f z - P_{m-1}(z, 0)` (Section 4.2, `main.tex:612`). -/
noncomputable def taylorSub (m : ℕ) (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z - wirtingerTaylor (closedBall (0 : ℂ) R) (m - 1) f z 0

/-- Unapplied defining equation for `taylorSub`. -/
theorem taylorSub_def (m : ℕ) (R : ℝ) (f : ℂ → ℂ) :
    taylorSub m R f = fun z ↦ f z - wirtingerTaylor (closedBall (0 : ℂ) R) (m - 1) f z 0 := by rfl

/-- Evaluation formula for `taylorSub`. -/
@[simp]
theorem taylorSub_apply (m : ℕ) (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    taylorSub m R f z = f z - wirtingerTaylor (closedBall (0 : ℂ) R) (m - 1) f z 0 := by rfl

/-- Identification of the degree `m - 1` Wirtinger Taylor polynomial at `0` with `initialPoly`. -/
private lemma wirtingerTaylor_at_zero_eq_initialPoly {m : ℕ} (hm : 1 ≤ m) (R : ℝ) (f : ℂ → ℂ) :
    (fun z : ℂ ↦ wirtingerTaylor (closedBall (0 : ℂ) R) (m - 1) f z 0) =
      fun z : ℂ ↦ initialPoly m 1
        (fun i j _ _ ↦ wirtingerIter (closedBall (0 : ℂ) R) i j f 0) z 0 := by
  ext z
  rw [wirtingerTaylor_apply, initialPoly_apply, show m - 1 + 1 = m by omega]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ ∑ i : Fin (l + 1),
    (((i.1.factorial : ℂ) * ((l - i.1).factorial : ℂ))⁻¹ *
      wirtingerIter (closedBall (0 : ℂ) R) i.1 (l - i.1) f 0) * (z ^ i.1 * conj z ^ (l - i.1)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    (((i.factorial : ℂ) * ((l - i).factorial : ℂ))⁻¹ *
      wirtingerIter (closedBall (0 : ℂ) R) i (l - i) f 0) * (z ^ i * conj z ^ (l - i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sub_zero, Nat.cast_mul]; ring

/-- Top-order Wirtinger derivatives of `taylorSub m R f` agree with those of `f` on `D_R`. -/
theorem wirtingerIter_taylorSub_top {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ m f (closedBall (0 : ℂ) R))
    {i j : ℕ} (hij : i + j = m) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    wirtingerIter (closedBall (0 : ℂ) R) i j (taylorSub m R f) z =
      wirtingerIter (closedBall (0 : ℂ) R) i j f z := by
  let P : ℂ → ℂ := fun w ↦ initialPoly m 1
    (fun a b _ _ ↦ wirtingerIter (closedBall (0 : ℂ) R) a b f 0) w 0
  have hP_cd : ContDiffOn ℝ (i + j : ℕ) P (closedBall (0 : ℂ) R) :=
    (contDiff_initialPoly_comp m 1 _ 0).contDiffOn.of_le le_top
  have hP_smul : ContDiffOn ℝ (i + j : ℕ) ((-1 : ℂ) • P) (closedBall (0 : ℂ) R) :=
    hP_cd.const_smul (-1 : ℂ)
  have hsub : taylorSub m R f = f + (-1 : ℂ) • P := by
    ext w
    rw [taylorSub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
      ← sub_eq_add_neg, congrFun (wirtingerTaylor_at_zero_eq_initialPoly hm R f) w]
  have hs := uniqueDiffOn_closedBall_zero hR
  rw [hsub, wirtingerIter_add hs (by rwa [hij]) hP_smul hz, Pi.add_apply,
    wirtingerIter_smul_complex hs (-1 : ℂ) hP_cd hz, Pi.smul_apply, smul_eq_mul,
    wirtingerIter_initialPoly_top hR m 1 _ hij 0 hz, mul_zero, add_zero]

/-- Taylor subtraction maps `C^{m+α}(D_R)` into `C_0^{m+α}(D_R)` for `m ≥ 1` and `0 < R`. -/
theorem isDiskCkAlphaZero_taylorSub {m : ℕ} (hm : 1 ≤ m) {α : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : IsDiskCkAlpha m α R f) :
    IsDiskCkAlphaZero m α R (taylorSub m R f) := by
  rcases isDiskCkAlpha_iff.mp hf with ⟨hcd, hhol⟩
  let P : ℂ → ℂ := fun w ↦ initialPoly m 1
    (fun a b _ _ ↦ wirtingerIter (closedBall (0 : ℂ) R) a b f 0) w 0
  have hP_top : ContDiff ℝ ⊤ P := contDiff_initialPoly_comp m 1 _ 0
  have hsub : taylorSub m R f = f + (-1 : ℂ) • P := by
    ext w
    rw [taylorSub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
      ← sub_eq_add_neg, congrFun (wirtingerTaylor_at_zero_eq_initialPoly hm R f) w]
  have hs := uniqueDiffOn_closedBall_zero hR
  refine isDiskCkAlphaZero_iff.mpr ⟨isDiskCkAlpha_iff.mpr
    ⟨by rw [hsub]; exact hcd.add ((hP_top.contDiffOn.of_le le_top).const_smul (-1 : ℂ)),
      fun i j hij ↦ (memHolder_domRestrict_congr
        (fun z hz ↦ wirtingerIter_taylorSub_top hm hR hcd hij hz)).mpr (hhol i j hij)⟩,
    fun i j hij ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hP_cd : ContDiffOn ℝ (i + j : ℕ) P (closedBall (0 : ℂ) R) := hP_top.contDiffOn.of_le le_top
  have hP_smul : ContDiffOn ℝ (i + j : ℕ) ((-1 : ℂ) • P) (closedBall (0 : ℂ) R) :=
    hP_cd.const_smul (-1 : ℂ)
  rw [hsub, wirtingerIter_add hs (hcd.of_le (by exact_mod_cast hij.le)) hP_smul h0, Pi.add_apply,
    wirtingerIter_smul_complex hs (-1 : ℂ) hP_cd h0, Pi.smul_apply, smul_eq_mul,
    wirtingerIter_initialPoly_at_zero hR m 1 _ hij 0]
  ring

/-- Taylor subtraction preserves the `C^{m+α}` top-order seminorm `diskCkNorm m α R`. -/
theorem diskCkNorm_taylorSub {m : ℕ} (hm : 1 ≤ m) {α : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ m f (closedBall (0 : ℂ) R)) :
    diskCkNorm m α R (taylorSub m R f) = diskCkNorm m α R f := by
  simp only [diskCkNorm_def]
  refine Finset.sup'_congr _ rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact diskHolderNorm_congr fun z hz ↦ wirtingerIter_taylorSub_top hm hR hf (by omega) hz

end MonomialsAndTaylor

/-! ### 2. Section 4.2 Integral Operators `ω` and `Θ` on `B(R)` -/

section IntegralOperatorsOnBanach

/-- Helper: `IsDiskCkAlpha 0 α R h` from `ContinuousOn` and `MemHolder α`. -/
private lemma isDiskCkAlpha_zero_of_continuousOn_memHolder {α : ℝ≥0} {R : ℝ} {h : ℂ → ℂ}
    (hc : ContinuousOn h (closedBall (0 : ℂ) R))
    (hm : MemHolder α ((closedBall (0 : ℂ) R).domRestrict h)) :
    IsDiskCkAlpha 0 α R h := by
  refine isDiskCkAlpha_iff.mpr ⟨contDiffOn_zero.mpr hc, fun i j hij ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
  simpa [wirtingerIter_zero_zero] using hm

/-- Linearity (subtraction) of `iteratedCauchyOp R ν μ` on `C^α(D_R)` functions. -/
theorem iteratedCauchyOp_sub {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R)
    (μ ν : ℕ) {f g : ℂ → ℂ} (hf : IsDiskCkAlpha 0 α R f) (hg : IsDiskCkAlpha 0 α R g) (z : ℂ) :
    iteratedCauchyOp R ν μ (fun w ↦ f w - g w) z =
      iteratedCauchyOp R ν μ f z - iteratedCauchyOp R ν μ g z := by
  have hint_c : ∀ (w : ℂ) {u : ℂ → ℂ}, ContinuousOn u (closedBall (0 : ℂ) R) →
      IntegrableOn (fun ζ ↦ (w - ζ)⁻¹ * u ζ) (ball (0 : ℂ) R) := fun w {u} hu ↦
    integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball
      ((hu.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (fun ζ hζ ↦ norm_le_diskSupNorm hu (ball_subset_closedBall hζ)) w
  induction ν generalizing z with
  | zero =>
    induction μ generalizing z with
    | zero => simp [iteratedCauchyOp_zero_zero]
    | succ μ ih =>
      have hfu : ContinuousOn (iteratedCauchyOp R 0 μ f) (closedBall (0 : ℂ) R) :=
        (isDiskCkAlpha_iff.mp (iteratedCauchyOp_isDiskCkAlpha hα hα1 hR μ 0 hf).1).1.continuousOn
      have hgu : ContinuousOn (iteratedCauchyOp R 0 μ g) (closedBall (0 : ℂ) R) :=
        (isDiskCkAlpha_iff.mp (iteratedCauchyOp_isDiskCkAlpha hα hα1 hR μ 0 hg).1).1.continuousOn
      rw [iteratedCauchyOp_zero_succ, iteratedCauchyOp_zero_succ, iteratedCauchyOp_zero_succ,
        conjCauchyGreenOp_congr_ball (fun ζ _ ↦ ih ζ),
        conjCauchyGreenOp_sub_of_integrableOn
          (hint_c z (Complex.continuous_conj.comp_continuousOn hfu))
          (hint_c z (Complex.continuous_conj.comp_continuousOn hgu))]
  | succ ν ih =>
    have hfu : ContinuousOn (iteratedCauchyOp R ν μ f) (closedBall (0 : ℂ) R) :=
      (isDiskCkAlpha_iff.mp (iteratedCauchyOp_isDiskCkAlpha hα hα1 hR μ ν hf).1).1.continuousOn
    have hgu : ContinuousOn (iteratedCauchyOp R ν μ g) (closedBall (0 : ℂ) R) :=
      (isDiskCkAlpha_iff.mp (iteratedCauchyOp_isDiskCkAlpha hα hα1 hR μ ν hg).1).1.continuousOn
    rw [iteratedCauchyOp_succ_left, iteratedCauchyOp_succ_left, iteratedCauchyOp_succ_left,
      cauchyGreenOp_congr_ball (fun ζ _ ↦ ih ζ),
      cauchyGreenOp_sub_of_integrableOn (hint_c z hfu) (hint_c z hgu)]

/-- The raw iterated Cauchy–Green composition `ω^r(f) = T^ν T̄^μ (a^r(·, jetEval f))`
(Section 4.2, `main.tex:608`). -/
noncomputable def omegaOp (μ ν m n : ℕ) (a : JetInput m n → (Fin n → ℂ)) (α : ℝ≥0) (R : ℝ)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) : ℂ → ℂ :=
  iteratedCauchyOp R ν μ (fun z ↦ rhsEval m n a R f z r)

/-- Unapplied defining equation for `omegaOp`. -/
theorem omegaOp_def (μ ν m n : ℕ) (a : JetInput m n → (Fin n → ℂ)) (α : ℝ≥0) (R : ℝ)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) :
    omegaOp μ ν m n a α R f r = iteratedCauchyOp R ν μ (fun z ↦ rhsEval m n a R f z r) := by rfl

/-- Evaluation formula for `omegaOp`. -/
@[simp]
theorem omegaOp_apply (μ ν m n : ℕ) (a : JetInput m n → (Fin n → ℂ)) (α : ℝ≥0) (R : ℝ)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) (z : ℂ) :
    omegaOp μ ν m n a α R f r z =
      iteratedCauchyOp R ν μ (fun w ↦ rhsEval m n a R f w r) z := by rfl

/-- The Banach-space integral operator `Θ : B(R) → B(R)` obtained by subtracting the degree
`m - 1` Wirtinger Taylor polynomial of `ω^r(f)` at `0` (Section 4.2, `main.tex:612–619`). -/
noncomputable def thetaOp (μ ν m n : ℕ) (a : JetInput m n → (Fin n → ℂ)) (α : ℝ≥0) (R : ℝ)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) : DiskCkAlphaZeroSpace m α R := by
  classical
  exact if h : IsDiskCkAlphaZero m α R (taylorSub m R (omegaOp μ ν m n a α R f r)) then
    DiskCkAlphaZeroSpace.ofFun (taylorSub m R (omegaOp μ ν m n a α R f r)) h
  else 0

/-- Helper: `omegaOp ... f r` is `C^{m+α}(D_R)` and satisfies `∂^μ ∂̄^ν ω^r = rhsEval · r`. -/
private lemma omegaOp_isDiskCkAlpha_and_inv {μ ν m n : ℕ} (hμν : μ + ν = m)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) :
    IsDiskCkAlpha m α R (omegaOp μ ν m n a α R f r) ∧
      EqOn (wirtingerIter (closedBall (0 : ℂ) R) μ ν (omegaOp μ ν m n a α R f r))
        (fun z ↦ rhsEval m n a R f z r) (closedBall (0 : ℂ) R) := by
  have hα_pos : 0 < α := by exact_mod_cast hα0
  have hα_lt1 : α < 1 := by exact_mod_cast hα1
  obtain ⟨hc, hmem⟩ := rhsEval_continuousOn_and_memHolder hR₀ hR hRR₀ hα0 hα1.le ha f r
  obtain ⟨hck, hinv⟩ := iteratedCauchyOp_isDiskCkAlpha hα_pos hα_lt1 hR μ ν
    (isDiskCkAlpha_zero_of_continuousOn_memHolder hc hmem)
  rw [hμν] at hck
  exact ⟨hck, hinv⟩

/-- Under the standing hypotheses, `taylorSub m R (omegaOp ... f r)` lies in `C_0^{m+α}(D_R)`. -/
theorem isDiskCkAlphaZero_taylorSub_omegaOp {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) :
    IsDiskCkAlphaZero m α R (taylorSub m R (omegaOp μ ν m n a α R f r)) :=
  isDiskCkAlphaZero_taylorSub hm hR
    (omegaOp_isDiskCkAlpha_and_inv hμν hα0 hα1 hR₀ hR hRR₀ ha f r).1

/-- Evaluation of `thetaOp` on `closedBall 0 R` equals `taylorSub m R (omegaOp ... f r)`. -/
theorem thetaOp_eqOn_taylorSub {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) :
    EqOn (thetaOp μ ν m n a α R f r).toFun (taylorSub m R (omegaOp μ ν m n a α R f r))
      (closedBall (0 : ℂ) R) := by
  have hmem := isDiskCkAlphaZero_taylorSub_omegaOp hμν hm hα0 hα1 hR₀ hR hRR₀ ha f r
  have hth : thetaOp μ ν m n a α R f r =
      DiskCkAlphaZeroSpace.ofFun (taylorSub m R (omegaOp μ ν m n a α R f r)) hmem := by
    classical simp only [thetaOp, hmem, ↓reduceDIte]
  intro z hz; rw [hth]; exact DiskCkAlphaZeroSpace.ofFun_apply_of_mem _ hmem hz

/-- Differential inversion identity for `Θ`: `∂^μ ∂̄^ν (Θ f)_r = a^r(·, jetEval f)` on `D_R`. -/
theorem wirtingerIter_thetaOp {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    wirtingerIter (closedBall (0 : ℂ) R) μ ν (thetaOp μ ν m n a α R f r).toFun z =
      rhsEval m n a R f z r := by
  obtain ⟨hom_ck, hom_inv⟩ := omegaOp_isDiskCkAlpha_and_inv hμν hα0 hα1 hR₀ hR hRR₀ ha f r
  rw [wirtingerIter_congr (thetaOp_eqOn_taylorSub hμν hm hα0 hα1 hR₀ hR hRR₀ ha f r) hz,
    wirtingerIter_taylorSub_top hm hR (isDiskCkAlpha_iff.mp hom_ck).1 hμν hz]
  exact hom_inv hz

/-- Componentwise norm identity for `thetaOp f r - thetaOp g r`. -/
private lemma norm_thetaOp_sub_comp_eq {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (f g : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) :
    ‖thetaOp μ ν m n a α R f r - thetaOp μ ν m n a α R g r‖ =
      diskCkNorm m α R (iteratedCauchyOp R ν μ
        (fun z ↦ rhsEval m n a R f z r - rhsEval m n a R g z r)) := by
  have hα_pos : 0 < α := by exact_mod_cast hα0
  have hα_lt1 : α < 1 := by exact_mod_cast hα1
  have hs := uniqueDiffOn_closedBall_zero hR
  obtain ⟨hcf, hmf⟩ := rhsEval_continuousOn_and_memHolder hR₀ hR hRR₀ hα0 hα1.le ha f r
  obtain ⟨hcg, hmg⟩ := rhsEval_continuousOn_and_memHolder hR₀ hR hRR₀ hα0 hα1.le ha g r
  have hf0 := isDiskCkAlpha_zero_of_continuousOn_memHolder hcf hmf
  have hg0 := isDiskCkAlpha_zero_of_continuousOn_memHolder hcg hmg
  have hcd_omf := (isDiskCkAlpha_iff.mp
    (omegaOp_isDiskCkAlpha_and_inv hμν hα0 hα1 hR₀ hR hRR₀ ha f r).1).1
  have hcd_omg := (isDiskCkAlpha_iff.mp
    (omegaOp_isDiskCkAlpha_and_inv hμν hα0 hα1 hR₀ hR hRR₀ ha g r).1).1
  have hcd_thf := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp
    (thetaOp μ ν m n a α R f r).mem).1).1
  have hcd_thg := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp
    (thetaOp μ ν m n a α R g r).mem).1).1
  have heqf := thetaOp_eqOn_taylorSub hμν hm hα0 hα1 hR₀ hR hRR₀ ha f r
  have heqg := thetaOp_eqOn_taylorSub hμν hm hα0 hα1 hR₀ hR hRR₀ ha g r
  rw [DiskCkAlphaZeroSpace.norm_def, diskCkNorm_def, diskCkNorm_def]
  refine Finset.sup'_congr _ rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsum : i + (m - i) = m := by omega
  refine diskHolderNorm_congr fun z hz ↦ ?_
  have hsub_th : (thetaOp μ ν m n a α R f r - thetaOp μ ν m n a α R g r).toFun =
      (thetaOp μ ν m n a α R f r).toFun + (-1 : ℂ) • (thetaOp μ ν m n a α R g r).toFun := by
    ext w; simp [sub_eq_add_neg]
  have hsub_om : iteratedCauchyOp R ν μ
      (fun w ↦ rhsEval m n a R f w r - rhsEval m n a R g w r) =
      omegaOp μ ν m n a α R f r + (-1 : ℂ) • omegaOp μ ν m n a α R g r := by
    ext w
    rw [iteratedCauchyOp_sub hα_pos hα_lt1 hR μ ν hf0 hg0 w]
    simp [omegaOp_apply, sub_eq_add_neg]
  have hcd_thg' : ContDiffOn ℝ (i + (m - i) : ℕ)
      ((-1 : ℂ) • (thetaOp μ ν m n a α R g r).toFun) (closedBall (0 : ℂ) R) := by
    rw [hsum]; exact hcd_thg.const_smul (-1 : ℂ)
  have hcd_omg' : ContDiffOn ℝ (i + (m - i) : ℕ)
      ((-1 : ℂ) • omegaOp μ ν m n a α R g r) (closedBall (0 : ℂ) R) := by
    rw [hsum]; exact hcd_omg.const_smul (-1 : ℂ)
  rw [hsub_th, wirtingerIter_add hs (by rwa [hsum]) hcd_thg' hz, Pi.add_apply,
    wirtingerIter_smul_complex hs (-1 : ℂ) (by rwa [hsum]) hz, Pi.smul_apply, smul_eq_mul,
    wirtingerIter_congr heqf hz, wirtingerIter_congr heqg hz,
    wirtingerIter_taylorSub_top hm hR hcd_omf hsum hz,
    wirtingerIter_taylorSub_top hm hR hcd_omg hsum hz,
    hsub_om, wirtingerIter_add hs (by rwa [hsum]) hcd_omg' hz, Pi.add_apply,
    wirtingerIter_smul_complex hs (-1 : ℂ) (by rwa [hsum]) hz, Pi.smul_apply, smul_eq_mul]

/-- Contraction estimate for `Θ` on `A(R, γ)` (Section 4.2.1, `main.tex:624–635`):
given an `R`-independent operator norm bound `C_T` for `T^ν T̄^μ`, there is `δ(R) → 0` such that
`‖Θ f - Θ g‖ ≤ C_T * δ(R) * ‖f - g‖` on `A(R, γ)`. -/
theorem norm_thetaOp_sub_le {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ γ : ℝ}
    (hR₀ : 0 < R₀) (hγ : 0 ≤ γ)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    {C_T : ℝ} (hC_T : 0 < C_T)
    (hCT_bd : ∀ R : ℝ, 0 < R → ∀ h : ℂ → ℂ, IsDiskCkAlpha 0 α R h →
      diskCkNorm m α R (iteratedCauchyOp R ν μ h) ≤ C_T * diskHolderNorm α R h) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[Ioi 0] 0) (𝓝 0) ∧ (∀ R, 0 ≤ δ R) ∧
      ∀ R, 0 < R → R ≤ R₀ →
      ∀ f g : Fin n → DiskCkAlphaZeroSpace m α R, ‖f‖ ≤ γ → ‖g‖ ≤ γ →
        ‖thetaOp μ ν m n a α R f - thetaOp μ ν m n a α R g‖ ≤
          (C_T * δ R) * ‖f - g‖ := by
  obtain ⟨δ, hδ_tend, hδ_bd⟩ := rhsEval_sub_diskHolderNorm_le hR₀ hα0 hα1.le hγ ha
  refine ⟨fun R ↦ max (δ R) 0, ?_, fun R ↦ le_max_right _ _, fun R hR hRR₀ f g hf hg ↦ ?_⟩
  · simpa only [max_self] using hδ_tend.max (tendsto_const_nhds (x := (0 : ℝ)))
  · rw [pi_diskCkAlphaZeroSpace_norm_le_iff (by positivity)]
    intro r
    rw [Pi.sub_apply, norm_thetaOp_sub_comp_eq hμν hm hα0 hα1 hR₀ hR hRR₀ ha f g r]
    obtain ⟨hcf, hmf⟩ := rhsEval_continuousOn_and_memHolder hR₀ hR hRR₀ hα0 hα1.le ha f r
    obtain ⟨hcg, hmg⟩ := rhsEval_continuousOn_and_memHolder hR₀ hR hRR₀ hα0 hα1.le ha g r
    have hdiff0 : IsDiskCkAlpha 0 α R (fun z ↦ rhsEval m n a R f z r - rhsEval m n a R g z r) := by
      refine isDiskCkAlpha_zero_of_continuousOn_memHolder (hcf.sub hcg) ?_
      have hdom : (closedBall (0 : ℂ) R).domRestrict
          (fun z ↦ rhsEval m n a R f z r - rhsEval m n a R g z r) =
          (closedBall (0 : ℂ) R).domRestrict (fun z ↦ rhsEval m n a R f z r) +
          (-1 : ℂ) • (closedBall (0 : ℂ) R).domRestrict (fun z ↦ rhsEval m n a R g z r) := by
        ext x; simp [sub_eq_add_neg]
      rw [hdom]; exact hmf.add hmg.smul
    calc diskCkNorm m α R (iteratedCauchyOp R ν μ
          (fun z ↦ rhsEval m n a R f z r - rhsEval m n a R g z r))
        ≤ C_T * diskHolderNorm α R (fun z ↦ rhsEval m n a R f z r - rhsEval m n a R g z r) :=
          hCT_bd R hR _ hdiff0
      _ ≤ C_T * (δ R * ‖f - g‖) :=
          mul_le_mul_of_nonneg_left (hδ_bd R hR hRR₀ f g hf hg r) hC_T.le
      _ ≤ C_T * (max (δ R) 0 * ‖f - g‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hC_T.le
      _ = C_T * max (δ R) 0 * ‖f - g‖ := by ring

/-- Boundedness estimate for `Θ` on `A(R, γ)` (Section 4.2.2, `main.tex:626, 767`):
`‖Θ f‖ ≤ C_T * (‖a (0, 0)‖ + ρ(R))` with `ρ(R) → 0` as `R → 0⁺`. -/
theorem norm_thetaOp_le {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ γ : ℝ}
    (hR₀ : 0 < R₀) (hγ : 0 ≤ γ)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    {C_T : ℝ} (hC_T : 0 < C_T)
    (hCT_bd : ∀ R : ℝ, 0 < R → ∀ h : ℂ → ℂ, IsDiskCkAlpha 0 α R h →
      diskCkNorm m α R (iteratedCauchyOp R ν μ h) ≤ C_T * diskHolderNorm α R h) :
    ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[Ioi 0] 0) (𝓝 0) ∧ (∀ R, 0 ≤ ρ R) ∧
      ∀ R, 0 < R → R ≤ R₀ →
      ∀ f : Fin n → DiskCkAlphaZeroSpace m α R, ‖f‖ ≤ γ →
        ‖thetaOp μ ν m n a α R f‖ ≤ C_T * (‖a (0, 0)‖ + ρ R) := by
  obtain ⟨ρ, hρ_tend, hρ_bd⟩ := rhsEval_diskHolderNorm_le hR₀ hα0 hα1.le hγ ha
  refine ⟨fun R ↦ max (ρ R) 0, ?_, fun R ↦ le_max_right _ _, fun R hR hRR₀ f hf ↦ ?_⟩
  · simpa only [max_self] using hρ_tend.max (tendsto_const_nhds (x := (0 : ℝ)))
  · rw [pi_diskCkAlphaZeroSpace_norm_le_iff (mul_nonneg hC_T.le
      (add_nonneg (norm_nonneg _) (le_max_right _ _)))]
    intro r
    have hmem_th := isDiskCkAlphaZero_taylorSub_omegaOp hμν hm hα0 hα1 hR₀ hR hRR₀ ha f r
    have hth : thetaOp μ ν m n a α R f r =
        DiskCkAlphaZeroSpace.ofFun (taylorSub m R (omegaOp μ ν m n a α R f r)) hmem_th := by
      classical simp only [thetaOp, hmem_th, ↓reduceDIte]
    have hcd_om := (isDiskCkAlpha_iff.mp
      (omegaOp_isDiskCkAlpha_and_inv hμν hα0 hα1 hR₀ hR hRR₀ ha f r).1).1
    rw [hth, DiskCkAlphaZeroSpace.norm_ofFun_eq, diskCkNorm_taylorSub hm hR hcd_om, omegaOp_def]
    obtain ⟨hc, hmem⟩ := rhsEval_continuousOn_and_memHolder hR₀ hR hRR₀ hα0 hα1.le ha f r
    calc diskCkNorm m α R (iteratedCauchyOp R ν μ (fun z ↦ rhsEval m n a R f z r))
        ≤ C_T * diskHolderNorm α R (fun z ↦ rhsEval m n a R f z r) :=
          hCT_bd R hR _ (isDiskCkAlpha_zero_of_continuousOn_memHolder hc hmem)
      _ ≤ C_T * (‖a (0, 0) r‖ + ρ R) :=
          mul_le_mul_of_nonneg_left (hρ_bd R hR hRR₀ f hf r) hC_T.le
      _ ≤ C_T * (‖a (0, 0)‖ + max (ρ R) 0) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (norm_le_pi_norm (a (0, 0)) r) (le_max_left _ _)) hC_T.le

end IntegralOperatorsOnBanach

/-! ### 3. Section 5.1: Homogeneous Kernel Family and Zero Initial Values -/

section ZeroInitialValues

/-- One-parameter homogeneous degree-`m` kernel family `ψ_t` annihilated by `∂^μ ∂̄^ν`:
`t z^m e_0` if `1 ≤ ν`, and `t z̄^m e_0` if `ν = 0` (`main.tex:783`). -/
noncomputable def psiFamily (ν m n : ℕ) (hn : 1 ≤ n) (t : ℂ) (z : ℂ) (r : Fin n) : ℂ :=
  if r = ⟨0, hn⟩ then t * (z ^ (if 1 ≤ ν then m else 0) * conj z ^ (if 1 ≤ ν then 0 else m))
  else 0

/-- Unapplied defining equation for `psiFamily`. -/
theorem psiFamily_def (ν m n : ℕ) (hn : 1 ≤ n) (t : ℂ) :
    psiFamily ν m n hn t = fun z r ↦
      if r = ⟨0, hn⟩ then
        t * (z ^ (if 1 ≤ ν then m else 0) * conj z ^ (if 1 ≤ ν then 0 else m))
      else 0 := by rfl

/-- Evaluation formula for `psiFamily`. -/
@[simp]
theorem psiFamily_apply (ν m n : ℕ) (hn : 1 ≤ n) (t : ℂ) (z : ℂ) (r : Fin n) :
    psiFamily ν m n hn t z r =
      if r = ⟨0, hn⟩ then
        t * (z ^ (if 1 ≤ ν then m else 0) * conj z ^ (if 1 ≤ ν then 0 else m))
      else 0 := by rfl

/-- Top-order Wirtinger derivative of the degree-`m` homogeneous monomial in `psiFamily`. -/
private lemma wirtingerIter_psiMonom {R : ℝ} (hR : 0 < R) (ν m i j : ℕ) (hij : i + j = m)
    (t : ℂ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    wirtingerIter (closedBall (0 : ℂ) R) i j
      (fun w : ℂ ↦ t * (w ^ (if 1 ≤ ν then m else 0) * conj w ^ (if 1 ≤ ν then 0 else m))) z =
      if i = (if 1 ≤ ν then m else 0) then t * (m.factorial : ℂ) else 0 := by
  set a : ℕ := if 1 ≤ ν then m else 0
  set b : ℕ := if 1 ≤ ν then 0 else m
  have hab : a + b = m := by by_cases h : 1 ≤ ν <;> simp [a, b, h]
  have hs := uniqueDiffOn_closedBall_zero hR
  have hsm := wirtingerIter_smul_complex hs t (i := i) (j := j)
    ((contDiff_pow_mul_conj_pow a b).contDiffOn.of_le le_top) hz
  rw [show (fun w : ℂ ↦ t * (w ^ a * conj w ^ b)) = t • fun w : ℂ ↦ w ^ a * conj w ^ b from rfl,
    hsm, Pi.smul_apply, smul_eq_mul, wirtingerIter_pow_mul_conj_pow_closedBall hR i j a b hz]
  split_ifs with h1 h2 h2
  · have hb : j = b := by omega
    subst h2; subst hb
    by_cases h : 1 ≤ ν <;> simp [a, b, h, Nat.descFactorial_self]
  · exfalso; omega
  · exfalso; omega
  · simp

/-- Every component of `psiFamily` belongs to `C_0^{m+α}(D_R)` for `0 < R`. -/
theorem isDiskCkAlphaZero_psiFamily {R : ℝ} (hR : 0 < R) (ν m n : ℕ) (hn : 1 ≤ n)
    (α : ℝ≥0) (t : ℂ) (r : Fin n) :
    IsDiskCkAlphaZero m α R (fun z ↦ psiFamily ν m n hn t z r) := by
  set a : ℕ := if 1 ≤ ν then m else 0
  set b : ℕ := if 1 ≤ ν then 0 else m
  have hab : a + b = m := by by_cases h : 1 ≤ ν <;> simp [a, b, h]
  by_cases hr : r = ⟨0, hn⟩
  · have hfun : (fun z ↦ psiFamily ν m n hn t z r) = t • fun z : ℂ ↦ z ^ a * conj z ^ b := by
      ext z; simp [psiFamily_apply, hr, a, b]
    have hs := uniqueDiffOn_closedBall_zero hR
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
    rw [hfun]
    refine isDiskCkAlphaZero_iff.mpr ⟨isDiskCkAlpha_iff.mpr
      ⟨((contDiff_pow_mul_conj_pow a b).contDiffOn.of_le le_top).const_smul t, fun i j hij ↦ ?_⟩,
      fun i j hij ↦ ?_⟩
    · exact (memHolder_domRestrict_congr
        (fun z hz ↦ wirtingerIter_psiMonom hR ν m i j hij t hz)).mpr memHolder_const'
    · rw [wirtingerIter_smul_complex hs t
          ((contDiff_pow_mul_conj_pow a b).contDiffOn.of_le le_top) h0,
        Pi.smul_apply, smul_eq_mul, wirtingerIter_pow_mul_conj_pow_at_zero hs h0 i j a b]
      have hne : ¬(i = a ∧ j = b) := fun h ↦ by omega
      simp [hne]
  · have hfun : (fun z ↦ psiFamily ν m n hn t z r) = 0 := by ext z; simp [psiFamily_apply, hr]
    rw [hfun]; exact isDiskCkAlphaZero_zero m α R

/-- The homogeneous family `psiFamily` lies in the kernel of `∂^μ ∂̄^ν` on `closedBall 0 R`. -/
theorem wirtingerIter_psiFamily_eq_zero {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) (t : ℂ) (r : Fin n)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    wirtingerIter (closedBall (0 : ℂ) R) μ ν (fun w ↦ psiFamily ν m n hn t w r) z = 0 := by
  by_cases hr : r = ⟨0, hn⟩
  · have hfun : (fun w ↦ psiFamily ν m n hn t w r) =
        fun w ↦ t * (w ^ (if 1 ≤ ν then m else 0) * conj w ^ (if 1 ≤ ν then 0 else m)) := by
      ext w; simp [psiFamily_apply, hr]
    rw [hfun, wirtingerIter_psiMonom hR ν m μ ν hμν t hz]
    exact ite_eq_right_iff.mpr fun h ↦ by by_cases hν : 1 ≤ ν <;> simp [hν] at h <;> omega
  · have hfun : (fun w ↦ psiFamily ν m n hn t w r) = 0 := by ext w; simp [psiFamily_apply, hr]
    rw [hfun, wirtingerIter_zero]; rfl

/-- `psiFamily` lifted as an element of the Banach space `Fin n → DiskCkAlphaZeroSpace m α R`. -/
noncomputable def psiFamilyElem (ν m n : ℕ) (hn : 1 ≤ n) (α : ℝ≥0) {R : ℝ} (hR : 0 < R)
    (t : ℂ) : Fin n → DiskCkAlphaZeroSpace m α R :=
  fun r ↦ DiskCkAlphaZeroSpace.ofFun (fun z ↦ psiFamily ν m n hn t z r)
    (isDiskCkAlphaZero_psiFamily hR ν m n hn α t r)

/-- Exact `R`-independent norm of `psiFamilyElem`: `‖ψ_t‖ = ‖t‖ * m!`. -/
theorem norm_psiFamilyElem (ν m n : ℕ) (hn : 1 ≤ n) (α : ℝ≥0) {R : ℝ} (hR : 0 < R) (t : ℂ) :
    ‖psiFamilyElem ν m n hn α hR t‖ = ‖t‖ * (m.factorial : ℝ) := by
  set a : ℕ := if 1 ≤ ν then m else 0
  have ha_le : a ≤ m := by by_cases h : 1 ≤ ν <;> simp [a, h]
  have hcomp0 : ‖psiFamilyElem ν m n hn α hR t ⟨0, hn⟩‖ = ‖t‖ * (m.factorial : ℝ) := by
    rw [psiFamilyElem, DiskCkAlphaZeroSpace.norm_ofFun_eq, diskCkNorm_def]
    have hfun : (fun z ↦ psiFamily ν m n hn t z ⟨0, hn⟩) =
        fun z ↦ t * (z ^ (if 1 ≤ ν then m else 0) * conj z ^ (if 1 ≤ ν then 0 else m)) := by
      ext z; simp [psiFamily_apply]
    rw [hfun]
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
    · have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [diskHolderNorm_congr (fun z hz ↦ wirtingerIter_psiMonom hR ν m i (m - i) (by omega) t hz)]
      by_cases hia : i = a
      · simp [a, hia, diskHolderNorm_const hR.le]
      · have hzero :
            (fun _ : ℂ ↦ if i = (if 1 ≤ ν then m else 0) then t * (m.factorial : ℂ) else 0) =
            (0 : ℂ → ℂ) := by ext; exact ite_eq_right_iff.mpr fun h ↦ (hia h).elim
        rw [hzero, diskHolderNorm_zero]; positivity
    · have ha_mem : a ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)
      refine le_trans (le_of_eq ?_)
        (Finset.le_sup' (f := fun i ↦ diskHolderNorm α R
          (wirtingerIter (closedBall (0 : ℂ) R) i (m - i)
            (fun w ↦ t * (w ^ (if 1 ≤ ν then m else 0) * conj w ^ (if 1 ≤ ν then 0 else m)))))
          ha_mem)
      rw [diskHolderNorm_congr (fun z hz ↦ wirtingerIter_psiMonom hR ν m a (m - a) (by omega) t hz)]
      simp [a, diskHolderNorm_const hR.le]
  refine le_antisymm ?_ (hcomp0 ▸ norm_le_pi_norm (psiFamilyElem ν m n hn α hR t) ⟨0, hn⟩)
  rw [pi_diskCkAlphaZeroSpace_norm_le_iff (by positivity)]
  intro r
  by_cases hr : r = ⟨0, hn⟩
  · rw [hr, hcomp0]
  · have hzero : psiFamilyElem ν m n hn α hR t r = 0 := by
      ext z
      rw [psiFamilyElem, DiskCkAlphaZeroSpace.ofFun_apply, DiskCkAlphaZeroSpace.zero_apply]
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · simp [Set.indicator_of_mem hz, psiFamily_apply, hr]
      · exact Set.indicator_of_notMem hz _
    rw [hzero, norm_zero]; positivity

/-- **Section 5.1 (`main.tex:774–786`)**: Local existence of infinitely many `C_0^{m+α}(D_R)`
solutions to `∂^μ ∂̄^ν u = a(z, u, D^1 u, ..., D^{m-1} u)` with vanishing initial values up to
order `m - 1` at the origin. -/
theorem theorem_1_1_zero_initial {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ R₀ ∧ ∀ R : ℝ, 0 < R → R ≤ R₁ →
      {u : ℂ → (Fin n → ℂ) |
        (∀ z ∉ closedBall (0 : ℂ) R, u z = 0) ∧
        (∀ r : Fin n, IsDiskCkAlpha m α R (fun z ↦ u z r)) ∧
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin n,
          wirtingerIter (closedBall (0 : ℂ) R) μ ν (fun w ↦ u w r) z =
            a (z, jetEval (closedBall (0 : ℂ) R) m n u z) r) ∧
        (∀ i j : ℕ, i + j < m → ∀ r : Fin n,
          wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ u w r) 0 = 0)}.Infinite := by
  have hα_pos : 0 < α := by exact_mod_cast hα0
  have hα_lt1 : α < 1 := by exact_mod_cast hα1
  obtain ⟨C_T, hC_T, hCT_bd⟩ := exists_const_diskCkNorm_iteratedCauchyOp_le hα_pos hα_lt1 μ ν m hμν
  set γ₀ : ℝ := max 1 (4 * C_T * ‖a (0, 0)‖ + 1)
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCT_a0 : C_T * ‖a (0, 0)‖ < γ₀ / 4 := by
    have : 4 * C_T * ‖a (0, 0)‖ + 1 ≤ γ₀ := le_max_right _ _; linarith
  obtain ⟨δ, hδ_tend, hδ_nn, hδ_bd⟩ :=
    norm_thetaOp_sub_le hμν hm hα0 hα1 hR₀ hγ₀_pos.le ha hC_T hCT_bd
  obtain ⟨ρ, hρ_tend, hρ_nn, hρ_bd⟩ :=
    norm_thetaOp_le hμν hm hα0 hα1 hR₀ hγ₀_pos.le ha hC_T hCT_bd
  have hρ_ev : {R : ℝ | C_T * ρ R < γ₀ / 4} ∈ 𝓝[Ioi (0 : ℝ)] 0 := by
    have ht : Tendsto (fun R ↦ C_T * ρ R) (𝓝[Ioi 0] 0) (𝓝 0) := by
      simpa using hρ_tend.const_mul C_T
    exact (Metric.tendsto_nhds.mp ht (γ₀ / 4) (by linarith)).mono fun R hR ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_T.le (hρ_nn R))] at hR; exact hR
  have hδ_ev : {R : ℝ | C_T * δ R < 3 / 4} ∈ 𝓝[Ioi (0 : ℝ)] 0 := by
    have ht : Tendsto (fun R ↦ C_T * δ R) (𝓝[Ioi 0] 0) (𝓝 0) := by
      simpa using hδ_tend.const_mul C_T
    exact (Metric.tendsto_nhds.mp ht (3 / 4) (by norm_num)).mono fun R hR ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_T.le (hδ_nn R))] at hR; exact hR
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.mem_nhdsWithin_iff.mp hρ_ev
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.mem_nhdsWithin_iff.mp hδ_ev
  set R₁ : ℝ := min R₀ (min (d₁ / 2) (d₂ / 2))
  have hR₁_pos : 0 < R₁ := lt_min hR₀ (lt_min (half_pos hd₁_pos) (half_pos hd₂_pos))
  have hR₁_le : R₁ ≤ R₀ := min_le_left _ _
  refine ⟨R₁, hR₁_pos, hR₁_le, fun R hR hRR₁ ↦ ?_⟩
  have hRR₀ : R ≤ R₀ := hRR₁.trans hR₁_le
  have hδ_small : ∀ R', 0 < R' → R' ≤ R₁ → C_T * δ R' ≤ 3 / 4 := fun R' hR' hR'₁ ↦ by
    have h1 : R' < d₂ := by
      have := hR'₁.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
    exact (hd₂ ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR']; exact h1, hR'⟩).le
  have hη_small : ∀ R', 0 < R' → R' ≤ R₁ → C_T * (‖a (0, 0)‖ + ρ R') ≤ γ₀ / 2 :=
    fun R' hR' hR'₁ ↦ by
      have h1 : R' < d₁ := by
        have := hR'₁.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
      have h2 : C_T * ρ R' < γ₀ / 4 :=
        hd₁ ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR']; exact h1, hR'⟩
      linarith
  set tmax : ℝ := γ₀ / (2 * (m.factorial : ℝ))
  have htmax_pos : 0 < tmax := div_pos hγ₀_pos (by positivity)
  have hex : ∀ s : ℝ, s ∈ Icc (0 : ℝ) tmax →
      ∃ u : Fin n → DiskCkAlphaZeroSpace m α R,
        ‖u‖ ≤ γ₀ ∧ u = psiFamilyElem ν m n hn α hR (s : ℂ) + thetaOp μ ν m n a α R u := by
    intro s hs
    have hψ_bd : ‖psiFamilyElem ν m n hn α hR (s : ℂ)‖ ≤ γ₀ / 2 := by
      rw [norm_psiFamilyElem, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      calc s * (m.factorial : ℝ) ≤ tmax * (m.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hs.2 hfac.le
        _ = γ₀ / 2 := by dsimp only [tmax]; field_simp [hfac.ne']
    obtain ⟨u, hu, _, _⟩ := lemma_4_1_iteration
      (B := fun R' ↦ Fin n → DiskCkAlphaZeroSpace m α R')
      (Θ := fun R' ↦ thetaOp μ ν m n a α R')
      (δ := fun R' _ ↦ C_T * δ R')
      (η := fun R' _ ↦ C_T * (‖a (0, 0)‖ + ρ R'))
      hγ₀_pos
      (fun R' hR' hR'₁ Ω Ω' hΩ hΩ' ↦ hδ_bd R' hR' (hR'₁.trans hR₁_le) Ω' Ω hΩ' hΩ)
      (fun R' hR' hR'₁ Ω hΩ ↦ hρ_bd R' hR' (hR'₁.trans hR₁_le) Ω hΩ)
      hδ_small hη_small hR hRR₁ hψ_bd
    exact ⟨u, hu⟩
  choose sol hsol_norm hsol_eq using fun s : Icc (0 : ℝ) tmax ↦ hex s.1 s.2
  let mkSol : Icc (0 : ℝ) tmax → (ℂ → (Fin n → ℂ)) := fun s z r ↦ (sol s r).toFun z
  have hmem_set : ∀ s : Icc (0 : ℝ) tmax,
      (∀ z ∉ closedBall (0 : ℂ) R, mkSol s z = 0) ∧
      (∀ r : Fin n, IsDiskCkAlpha m α R (fun z ↦ mkSol s z r)) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin n,
        wirtingerIter (closedBall (0 : ℂ) R) μ ν (fun w ↦ mkSol s w r) z =
          a (z, jetEval (closedBall (0 : ℂ) R) m n (mkSol s) z) r) ∧
      (∀ i j : ℕ, i + j < m → ∀ r : Fin n,
        wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ mkSol s w r) 0 = 0) := by
    intro s
    refine ⟨fun z hz ↦ funext fun r ↦ (sol s r).support_zero z hz,
      fun r ↦ (isDiskCkAlphaZero_iff.mp (sol s r).mem).1,
      fun z hz r ↦ ?_, fun i j hij r ↦ (isDiskCkAlphaZero_iff.mp (sol s r).mem).2 i j hij⟩
    have hcomp : sol s r = psiFamilyElem ν m n hn α hR (s.1 : ℂ) r +
        thetaOp μ ν m n a α R (sol s) r := congrFun (hsol_eq s) r
    have hfun : (fun w ↦ mkSol s w r) =
        (psiFamilyElem ν m n hn α hR (s.1 : ℂ) r).toFun +
        (thetaOp μ ν m n a α R (sol s) r).toFun := by
      ext w; change (sol s r).toFun w = _; rw [hcomp]; rfl
    have hcd1 := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp
      (psiFamilyElem ν m n hn α hR (s.1 : ℂ) r).mem).1).1
    have hcd2 := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp
      (thetaOp μ ν m n a α R (sol s) r).mem).1).1
    have heq_psi : EqOn (psiFamilyElem ν m n hn α hR (s.1 : ℂ) r).toFun
        (fun w ↦ psiFamily ν m n hn (s.1 : ℂ) w r) (closedBall (0 : ℂ) R) :=
      fun w hw ↦ DiskCkAlphaZeroSpace.ofFun_apply_of_mem _ _ hw
    rw [hfun, wirtingerIter_add (uniqueDiffOn_closedBall_zero hR) (by rwa [hμν]) (by rwa [hμν]) hz,
      Pi.add_apply, wirtingerIter_congr heq_psi hz,
      wirtingerIter_psiFamily_eq_zero hμν hm hn hR (s.1 : ℂ) r hz, zero_add,
      wirtingerIter_thetaOp hμν hm hα0 hα1 hR₀ hR hRR₀ ha (sol s) r hz, rhsEval_apply]
  have hinj : Function.Injective mkSol := by
    intro s₁ s₂ heq
    have hsol_same : sol s₁ = sol s₂ := by funext r; ext z; exact congrFun (congrFun heq z) r
    have hψ_same : psiFamilyElem ν m n hn α hR (s₁.1 : ℂ) =
        psiFamilyElem ν m n hn α hR (s₂.1 : ℂ) := by
      have h1 := hsol_eq s₁; rw [hsol_same] at h1
      exact add_right_cancel (h1.symm.trans (hsol_eq s₂))
    have hz_mem : ((R / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hpt : (psiFamilyElem ν m n hn α hR (s₁.1 : ℂ) ⟨0, hn⟩).toFun ((R / 2 : ℝ) : ℂ) =
        (psiFamilyElem ν m n hn α hR (s₂.1 : ℂ) ⟨0, hn⟩).toFun ((R / 2 : ℝ) : ℂ) :=
      congrArg (fun f ↦ (f ⟨0, hn⟩).toFun ((R / 2 : ℝ) : ℂ)) hψ_same
    rw [psiFamilyElem, psiFamilyElem,
      DiskCkAlphaZeroSpace.ofFun_apply_of_mem _ _ hz_mem,
      DiskCkAlphaZeroSpace.ofFun_apply_of_mem _ _ hz_mem,
      psiFamily_apply, psiFamily_apply] at hpt
    simp only [↓reduceIte, Complex.conj_ofReal, ← pow_add,
      show (if 1 ≤ ν then m else 0) + (if 1 ≤ ν then 0 else m) = m by
        by_cases h : 1 ≤ ν <;> simp [h]] at hpt
    have hne : (((R / 2 : ℝ) : ℂ) ^ m) ≠ 0 :=
      pow_ne_zero m (Complex.ofReal_ne_zero.mpr (by linarith))
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hne hpt))
  have hinf_dom : Set.Infinite (Set.univ : Set (Icc (0 : ℝ) tmax)) :=
    Set.infinite_univ_iff.mpr (Set.Icc_infinite htmax_pos).to_subtype
  exact (hinf_dom.image hinj.injOn).mono (by rintro _ ⟨s, -, rfl⟩; exact hmem_set s)

end ZeroInitialValues

/-! ### 4. Section 5.2: Polynomial-Shift Regularity and Theorem 1.1 -/

section GeneralInitialValues

/-- Helper: `x ≤ D ^ (1 - α) * x ^ α` for `0 ≤ x ≤ D` and `α ≤ 1`. -/
private lemma le_rpow_one_sub_mul_rpow {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {x D : ℝ}
    (hx : 0 ≤ x) (hxD : x ≤ D) : x ≤ D ^ (1 - (α : ℝ)) * x ^ (α : ℝ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · exact mul_nonneg (Real.rpow_nonneg (hx.trans hxD) _) (Real.rpow_nonneg le_rfl _)
  · calc x = x ^ ((1 - (α : ℝ)) + (α : ℝ)) := by simp
      _ = x ^ (1 - (α : ℝ)) * x ^ (α : ℝ) := Real.rpow_add hpos _ _
      _ ≤ D ^ (1 - (α : ℝ)) * x ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxD (by linarith))
            (Real.rpow_nonneg hx _)

/-- Helper: a globally `C^1` map `g : E₁ × E₂ → F` on proper spaces is Lipschitz on
`closedBall 0 R ×ˢ closedBall 0 M`. -/
private lemma lipschitzOnWith_of_contDiff_closedBall_prod {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [ProperSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R M : ℝ} {g : E₁ × E₂ → F} (hg : ContDiff ℝ 1 g) :
    ∃ L : ℝ≥0, LipschitzOnWith L g (closedBall (0 : E₁) R ×ˢ closedBall (0 : E₂) M) := by
  set K : Set (E₁ × E₂) := closedBall (0 : E₁) R ×ˢ closedBall (0 : E₂) M
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_conv : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  obtain ⟨C, hC⟩ :=
    hK_comp.exists_bound_of_continuousOn (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩,
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun q _ ↦ hg.differentiable one_ne_zero q)
      (fun q hq ↦ by change ‖fderiv ℝ g q‖ ≤ max C 0; exact (hC q hq).trans (le_max_left _ _))
      hK_conv⟩

/-- Helper: a globally `C^1` map `g : E₁ × E₂ → F` on proper spaces is `α`-Hölder on
`closedBall 0 R ×ˢ closedBall 0 M` for `α ≤ 1`. -/
private lemma memHolder_of_contDiff_closedBall_prod {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [ProperSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {R M : ℝ} (hR : 0 ≤ R) {g : E₁ × E₂ → F} (hg : ContDiff ℝ 1 g) :
    MemHolder α ((closedBall (0 : E₁) R ×ˢ closedBall (0 : E₂) M).domRestrict g) := by
  set K : Set (E₁ × E₂) := closedBall (0 : E₁) R ×ˢ closedBall (0 : E₂) M
  obtain ⟨L, hL⟩ := lipschitzOnWith_of_contDiff_closedBall_prod (R := R) (M := M) hg
  set D : ℝ := 2 * max R M
  have hD : 0 ≤ D := mul_nonneg zero_le_two (le_trans hR (le_max_left R M))
  set C : ℝ≥0 := ⟨(L : ℝ) * D ^ (1 - (α : ℝ)),
    mul_nonneg (NNReal.coe_nonneg L) (Real.rpow_nonneg hD _)⟩
  have hhw : HolderOnWith C α g K := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hxy : dist x y ≤ D := by
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ = ‖x‖ + ‖y‖ := by simp [dist_eq_norm]
        _ ≤ max R M + max R M := add_le_add
            (max_le ((mem_closedBall_zero_iff.mp hx.1).trans (le_max_left R M))
              ((mem_closedBall_zero_iff.mp hx.2).trans (le_max_right R M)))
            (max_le ((mem_closedBall_zero_iff.mp hy.1).trans (le_max_left R M))
              ((mem_closedBall_zero_iff.mp hy.2).trans (le_max_right R M)))
        _ = D := by ring
    calc dist (g x) (g y) ≤ (L : ℝ) * dist x y := by simpa using hL.dist_le_mul x hx y hy
      _ ≤ (L : ℝ) * (D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (le_rpow_one_sub_mul_rpow hα dist_nonneg hxy) (NNReal.coe_nonneg L)
      _ = (C : ℝ) * dist x y ^ (α : ℝ) := by
          change _ = ((L : ℝ) * D ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ); ring
  exact (HolderWith.restrict_iff.mpr hhw).memHolder

/-- Polynomial-shift regularity (Section 5.2, `main.tex:788–791`): if `a` is `C^{1+α}` on
`jetDomain m n R₀`, then the shifted right-hand side
`b(z, η) = a(z, η + jetEval Set.univ m n (initialPoly m n c) z)` is also `C^{1+α}` on
`jetDomain m n R₀`. -/
theorem isRhsC1Alpha_shift {m n : ℕ} {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) :
    IsRhsC1Alpha m n α R₀
      (fun q : JetInput m n ↦ a (q.1, q.2 + jetEval Set.univ m n (initialPoly m n c) q.1)) := by
  let Φ : JetInput m n → JetInput m n :=
    fun q ↦ (q.1, q.2 + jetEval Set.univ m n (initialPoly m n c) q.1)
  have hΦ_cd : ContDiff ℝ ⊤ Φ :=
    contDiff_fst.prodMk (contDiff_snd.add ((contDiff_jetEval_initialPoly m n c).comp contDiff_fst))
  have hΦ_maps : MapsTo Φ (jetDomain m n R₀) (jetDomain m n R₀) := fun q hq ↦ by
    simpa [mem_jetDomain_iff, Φ] using mem_jetDomain_iff.mp hq
  have huΩ := uniqueDiffOn_jetDomain (m := m) (n := n) hR₀
  have ha_diff := (isRhsC1Alpha_iff.mp ha).1.differentiableOn one_ne_zero
  have hchain : ∀ q ∈ jetDomain m n R₀,
      fderivWithin ℝ (a ∘ Φ) (jetDomain m n R₀) q =
        (fderivWithin ℝ a (jetDomain m n R₀) (Φ q)).comp (fderiv ℝ Φ q) := fun q hq ↦
    ((ha_diff (Φ q) (hΦ_maps hq)).hasFDerivWithinAt.comp q
      (hΦ_cd.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt hΦ_maps).fderivWithin
      (huΩ q hq)
  refine isRhsC1Alpha_iff.mpr
    ⟨(isRhsC1Alpha_iff.mp ha).1.comp (hΦ_cd.contDiffOn.of_le le_top) hΦ_maps, fun M hM ↦ ?_⟩
  set K : Set (JetInput m n) := closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M
  obtain ⟨Mp0, hMp0⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (contDiff_jetEval_initialPoly m n c).continuous.continuousOn
  set Mp : ℝ := max Mp0 0
  have hΦ_K : MapsTo Φ K (closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) (M + Mp)) :=
    fun q hq ↦ ⟨hq.1, by
      rw [mem_closedBall_zero_iff]
      exact (norm_add_le q.2 _).trans
        (add_le_add (mem_closedBall_zero_iff.mp hq.2) ((hMp0 q.1 hq.1).trans (le_max_left _ _)))⟩
  obtain ⟨M₁, H₁, hM₁, hH₁, ha_bd, ha_hol⟩ :=
    isRhsC1Alpha_fderivWithin_bounds hR₀ (add_nonneg hM (le_max_right _ _)) ha
  obtain ⟨L_Φ, hL_Φ⟩ := lipschitzOnWith_of_contDiff_closedBall_prod (R := R₀) (M := M)
    (hΦ_cd.of_le le_top)
  have hdΦ_cd : ContDiff ℝ 1 (fderiv ℝ Φ) :=
    (hΦ_cd.of_le le_top : ContDiff ℝ (1 + 1 : WithTop ℕ∞) Φ).fderiv_right (by norm_num)
  obtain ⟨L_dΦ, hL_dΦ⟩ := lipschitzOnWith_of_contDiff_closedBall_prod (R := R₀) (M := M) hdΦ_cd
  obtain ⟨B_dΦ0, hB_dΦ0⟩ := ((isCompact_closedBall (0 : ℂ) R₀).prod
    (isCompact_closedBall (0 : JetSpace m n) M)).exists_bound_of_continuousOn
    hdΦ_cd.continuous.continuousOn
  set B_dΦ : ℝ := max B_dΦ0 0
  set D : ℝ := 2 * max R₀ M
  have hD : 0 ≤ D := mul_nonneg zero_le_two (le_trans hR₀.le (le_max_left R₀ M))
  set C_tot : ℝ≥0 := ⟨H₁ * (L_Φ : ℝ) ^ (α : ℝ) * B_dΦ + M₁ * (L_dΦ : ℝ) * D ^ (1 - (α : ℝ)),
    add_nonneg (mul_nonneg (mul_nonneg hH₁ (Real.rpow_nonneg (NNReal.coe_nonneg L_Φ) _))
      (le_max_right _ _)) (mul_nonneg (mul_nonneg hM₁ (NNReal.coe_nonneg L_dΦ))
        (Real.rpow_nonneg hD _))⟩
  have hhw : HolderOnWith C_tot α (fderivWithin ℝ (a ∘ Φ) (jetDomain m n R₀)) K :=
    HolderOnWith.of_dist_le fun q₁ hq₁ q₂ hq₂ ↦ by
      rw [dist_eq_norm, hchain q₁ (mem_jetDomain_iff.mpr hq₁.1),
        hchain q₂ (mem_jetDomain_iff.mpr hq₂.1)]
      set A₁ := fderivWithin ℝ a (jetDomain m n R₀) (Φ q₁)
      set A₂ := fderivWithin ℝ a (jetDomain m n R₀) (Φ q₂)
      set B₁ := fderiv ℝ Φ q₁; set B₂ := fderiv ℝ Φ q₂
      have hsplit : A₁.comp B₁ - A₂.comp B₂ = (A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
      have hΦ_lip : ‖Φ q₁ - Φ q₂‖ ≤ (L_Φ : ℝ) * ‖q₁ - q₂‖ := by
        simpa [dist_eq_norm] using hL_Φ.dist_le_mul q₁ hq₁ q₂ hq₂
      have hdΦ_lip : ‖B₁ - B₂‖ ≤ (L_dΦ : ℝ) * ‖q₁ - q₂‖ := by
        simpa [dist_eq_norm] using hL_dΦ.dist_le_mul q₁ hq₁ q₂ hq₂
      have hq_diam : ‖q₁ - q₂‖ ≤ D := by
        calc ‖q₁ - q₂‖ ≤ ‖q₁‖ + ‖q₂‖ := norm_sub_le q₁ q₂
          _ ≤ max R₀ M + max R₀ M := add_le_add
              (max_le ((mem_closedBall_zero_iff.mp hq₁.1).trans (le_max_left R₀ M))
                ((mem_closedBall_zero_iff.mp hq₁.2).trans (le_max_right R₀ M)))
              (max_le ((mem_closedBall_zero_iff.mp hq₂.1).trans (le_max_left R₀ M))
                ((mem_closedBall_zero_iff.mp hq₂.2).trans (le_max_right R₀ M)))
          _ = D := by ring
      have hA_diff : ‖A₁ - A₂‖ ≤ H₁ * ((L_Φ : ℝ) ^ (α : ℝ) * ‖q₁ - q₂‖ ^ (α : ℝ)) := by
        calc ‖A₁ - A₂‖ ≤ H₁ * ‖Φ q₁ - Φ q₂‖ ^ (α : ℝ) := ha_hol (Φ q₁) (hΦ_K hq₁) (Φ q₂) (hΦ_K hq₂)
          _ ≤ H₁ * ((L_Φ : ℝ) * ‖q₁ - q₂‖) ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hΦ_lip (NNReal.coe_nonneg α)) hH₁
          _ = H₁ * ((L_Φ : ℝ) ^ (α : ℝ) * ‖q₁ - q₂‖ ^ (α : ℝ)) := by
              rw [Real.mul_rpow (NNReal.coe_nonneg L_Φ) (norm_nonneg _)]
      have h1 : ‖(A₁ - A₂).comp B₁‖ ≤ H₁ * (L_Φ : ℝ) ^ (α : ℝ) * B_dΦ * ‖q₁ - q₂‖ ^ (α : ℝ) := by
        calc ‖(A₁ - A₂).comp B₁‖ ≤ ‖A₁ - A₂‖ * ‖B₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (H₁ * ((L_Φ : ℝ) ^ (α : ℝ) * ‖q₁ - q₂‖ ^ (α : ℝ))) * B_dΦ :=
              mul_le_mul hA_diff ((hB_dΦ0 q₁ hq₁).trans (le_max_left _ _)) (norm_nonneg _)
                (mul_nonneg hH₁ (mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg L_Φ) _)
                  (Real.rpow_nonneg (norm_nonneg _) _)))
          _ = H₁ * (L_Φ : ℝ) ^ (α : ℝ) * B_dΦ * ‖q₁ - q₂‖ ^ (α : ℝ) := by ring
      have h2 : ‖A₂.comp (B₁ - B₂)‖ ≤
          M₁ * (L_dΦ : ℝ) * D ^ (1 - (α : ℝ)) * ‖q₁ - q₂‖ ^ (α : ℝ) := by
        calc ‖A₂.comp (B₁ - B₂)‖ ≤ ‖A₂‖ * ‖B₁ - B₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M₁ * ((L_dΦ : ℝ) * ‖q₁ - q₂‖) :=
              mul_le_mul (ha_bd (Φ q₂) (hΦ_K hq₂)) hdΦ_lip (norm_nonneg _) hM₁
          _ ≤ M₁ * ((L_dΦ : ℝ) * (D ^ (1 - (α : ℝ)) * ‖q₁ - q₂‖ ^ (α : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (le_rpow_one_sub_mul_rpow hα (norm_nonneg _) hq_diam) (NNReal.coe_nonneg L_dΦ)) hM₁
          _ = M₁ * (L_dΦ : ℝ) * D ^ (1 - (α : ℝ)) * ‖q₁ - q₂‖ ^ (α : ℝ) := by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      change _ ≤ (H₁ * (L_Φ : ℝ) ^ (α : ℝ) * B_dΦ + M₁ * (L_dΦ : ℝ) * D ^ (1 - (α : ℝ))) *
        dist q₁ q₂ ^ (α : ℝ)
      rw [dist_eq_norm]; linarith
  exact (HolderWith.restrict_iff.mpr hhw).memHolder

/-- **Theorem 1.1 (`main.tex:94–102`, Section 5.2)**: For any `C^{1+α}` right-hand side `a` on
`D_{R₀} × JetSpace m n`, any `μ + ν = m ≥ 1`, `n ≥ 1`, and any initial Wirtinger jet `c` of order
`< m` at `0`, there exists `R₁ ∈ (0, R₀]` such that for every `0 < R ≤ R₁` there are infinitely
many `C^{m+α}(D_R)` solutions (extended by `0` outside `D_R`) to
`∂^μ ∂̄^ν u = a(z, u, D^1 u, ..., D^{m-1} u)` with `∂^i ∂̄^j u(0) = c_{i, j}` (`i + j < m`). -/
theorem theorem_1_1_local_existence {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ R₀ ∧ ∀ R : ℝ, 0 < R → R ≤ R₁ →
      {u : ℂ → (Fin n → ℂ) |
        (∀ z ∉ closedBall (0 : ℂ) R, u z = 0) ∧
        (∀ r : Fin n, IsDiskCkAlpha m α R (fun z ↦ u z r)) ∧
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin n,
          wirtingerIter (closedBall (0 : ℂ) R) μ ν (fun w ↦ u w r) z =
            a (z, jetEval (closedBall (0 : ℂ) R) m n u z) r) ∧
        (∀ i j : ℕ, (hij : i + j < m) → ∀ r : Fin n,
          wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ u w r) 0 = c i j hij r)}.Infinite := by
  classical
  let b : JetInput m n → (Fin n → ℂ) :=
    fun q ↦ a (q.1, q.2 + jetEval Set.univ m n (initialPoly m n c) q.1)
  obtain ⟨R₁, hR₁_pos, hR₁_le, hzero⟩ :=
    theorem_1_1_zero_initial hμν hm hn hα0 hα1 hR₀ (isRhsC1Alpha_shift hα1.le hR₀ ha c)
  refine ⟨R₁, hR₁_pos, hR₁_le, fun R hR hRR₁ ↦ ?_⟩
  let S₀ : Set (ℂ → (Fin n → ℂ)) :=
    {v : ℂ → (Fin n → ℂ) |
      (∀ z ∉ closedBall (0 : ℂ) R, v z = 0) ∧
      (∀ r : Fin n, IsDiskCkAlpha m α R (fun z ↦ v z r)) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin n,
        wirtingerIter (closedBall (0 : ℂ) R) μ ν (fun w ↦ v w r) z =
          b (z, jetEval (closedBall (0 : ℂ) R) m n v z) r) ∧
      (∀ i j : ℕ, i + j < m → ∀ r : Fin n,
        wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ v w r) 0 = 0)}
  let shift : (ℂ → (Fin n → ℂ)) → (ℂ → (Fin n → ℂ)) :=
    fun v z ↦ if z ∈ closedBall (0 : ℂ) R then v z + initialPoly m n c z else 0
  have hinj : Set.InjOn shift S₀ := fun u₁ hu₁ u₂ hu₂ heq ↦ funext fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · have hpt := congrFun heq z; simp only [shift, hz, ↓reduceIte] at hpt
      exact add_right_cancel hpt
    · rw [hu₁.1 z hz, hu₂.1 z hz]
  refine ((hzero R hR hRR₁).image hinj).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  have hs := uniqueDiffOn_closedBall_zero hR
  have heq_comp : ∀ r : Fin n, EqOn (fun z ↦ shift v z r)
      ((fun z ↦ v z r) + (fun z ↦ initialPoly m n c z r)) (closedBall (0 : ℂ) R) :=
    fun r z hz ↦ by simp only [shift, hz, ↓reduceIte, Pi.add_apply]
  refine ⟨fun z hz ↦ by simp only [shift, hz, ↓reduceIte],
    fun r ↦ isDiskCkAlpha_congr (heq_comp r)
      (isDiskCkAlpha_add hR (hv.2.1 r) (isDiskCkAlpha_initialPoly hR m n α c r)),
    fun z hz r ↦ ?_, fun i j hij r ↦ ?_⟩
  · have hcd_u := (isDiskCkAlpha_iff.mp (hv.2.1 r)).1
    have hcd_p : ContDiffOn ℝ m (fun w ↦ initialPoly m n c w r) (closedBall (0 : ℂ) R) :=
      (contDiff_initialPoly_comp m n c r).contDiffOn.of_le le_top
    have hjet : jetEval (closedBall (0 : ℂ) R) m n (shift v) z =
        jetEval (closedBall (0 : ℂ) R) m n v z +
          jetEval Set.univ m n (initialPoly m n c) z := by
      rw [← jetEval_initialPoly_closedBall_eq_univ hR m n c hz]
      ext p r' i'; simp only [jetEval_apply, Pi.add_apply]
      have hcd_u' := (isDiskCkAlpha_iff.mp (hv.2.1 r')).1
      have hcd_p' : ContDiffOn ℝ m (fun w ↦ initialPoly m n c w r') (closedBall (0 : ℂ) R) :=
        (contDiff_initialPoly_comp m n c r').contDiffOn.of_le le_top
      have hle : i'.1 + (p.1 - i'.1) ≤ m := by have := p.2; have := i'.2; omega
      rw [wirtingerIter_congr (heq_comp r') hz,
        wirtingerIter_add hs (hcd_u'.of_le (by exact_mod_cast hle))
          (hcd_p'.of_le (by exact_mod_cast hle)) hz, Pi.add_apply]
    rw [wirtingerIter_congr (heq_comp r) hz,
      wirtingerIter_add hs (by rwa [hμν]) (by rwa [hμν]) hz, Pi.add_apply,
      wirtingerIter_initialPoly_top hR m n c hμν r hz, add_zero, hv.2.2.1 z hz r, hjet]
  · have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
    have hcd_u := (isDiskCkAlpha_iff.mp (hv.2.1 r)).1
    have hcd_p : ContDiffOn ℝ m (fun w ↦ initialPoly m n c w r) (closedBall (0 : ℂ) R) :=
      (contDiff_initialPoly_comp m n c r).contDiffOn.of_le le_top
    rw [wirtingerIter_congr (heq_comp r) h0,
      wirtingerIter_add hs (hcd_u.of_le (by exact_mod_cast hij.le))
        (hcd_p.of_le (by exact_mod_cast hij.le)) h0, Pi.add_apply,
      hv.2.2.2 i j hij r, zero_add, wirtingerIter_initialPoly_at_zero hR m n c hij r]

/-- **Theorem 1.1 (closed-disk domain version)**: infinitely many distinct solutions
`v : closedBall (0 : ℂ) R → (Fin n → ℂ)` on `D_R`. -/
theorem theorem_1_1_local_existence_on_disk {μ ν m n : ℕ} (hμν : μ + ν = m) (hm : 1 ≤ m)
    (hn : 1 ≤ n) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (c : (i j : ℕ) → i + j < m → (Fin n → ℂ)) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ R₀ ∧ ∀ R : ℝ, 0 < R → R ≤ R₁ →
      {v : closedBall (0 : ℂ) R → (Fin n → ℂ) |
        ∃ u : ℂ → (Fin n → ℂ),
          (∀ z : closedBall (0 : ℂ) R, u z.1 = v z) ∧
          (∀ r : Fin n, IsDiskCkAlpha m α R (fun z ↦ u z r)) ∧
          (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin n,
            wirtingerIter (closedBall (0 : ℂ) R) μ ν (fun w ↦ u w r) z =
              a (z, jetEval (closedBall (0 : ℂ) R) m n u z) r) ∧
          (∀ i j : ℕ, (hij : i + j < m) → ∀ r : Fin n,
            wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ u w r) 0 =
              c i j hij r)}.Infinite := by
  obtain ⟨R₁, hR₁_pos, hR₁_le, hmain⟩ :=
    theorem_1_1_local_existence hμν hm hn hα0 hα1 hR₀ ha c
  refine ⟨R₁, hR₁_pos, hR₁_le, fun R hR hRR₁ ↦ ?_⟩
  let S : Set (ℂ → (Fin n → ℂ)) :=
    {u : ℂ → (Fin n → ℂ) |
      (∀ z ∉ closedBall (0 : ℂ) R, u z = 0) ∧
      (∀ r : Fin n, IsDiskCkAlpha m α R (fun z ↦ u z r)) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin n,
        wirtingerIter (closedBall (0 : ℂ) R) μ ν (fun w ↦ u w r) z =
          a (z, jetEval (closedBall (0 : ℂ) R) m n u z) r) ∧
      (∀ i j : ℕ, (hij : i + j < m) → ∀ r : Fin n,
        wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ u w r) 0 = c i j hij r)}
  let restr : (ℂ → (Fin n → ℂ)) → (closedBall (0 : ℂ) R → (Fin n → ℂ)) := fun u z ↦ u z.1
  have hinj : Set.InjOn restr S := fun u₁ hu₁ u₂ hu₂ heq ↦ funext fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · exact congrFun heq ⟨z, hz⟩
    · rw [hu₁.1 z hz, hu₂.1 z hz]
  refine ((hmain R hR hRR₁).image hinj).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, fun _ ↦ rfl, hu.2⟩

end GeneralInitialValues

/-! ### 5. Corollary 1.2 (First-Order Systems) and Concrete Non-Vacuity Check -/

section FirstOrderAndNonVacuity

/-- Isometric projection `JetSpace 1 n →L[ℝ] (Fin n → ℂ)` extracting the `0`-th order values. -/
private noncomputable def jetSpaceOneCLM (n : ℕ) : JetSpace 1 n →L[ℝ] (Fin n → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun η r ↦ η 0 r 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun η ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg η)]
      intro r
      exact (norm_le_pi_norm (η 0 r) 0).trans
        ((norm_le_pi_norm (η 0) r).trans (norm_le_pi_norm η 0))

/-- `jetSpaceOneCLM n` is norm-preserving. -/
private lemma norm_jetSpaceOneCLM (n : ℕ) (η : JetSpace 1 n) : ‖jetSpaceOneCLM n η‖ = ‖η‖ := by
  refine le_antisymm ?_ ?_
  · exact ((jetSpaceOneCLM n).le_of_opNorm_le_of_le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) le_rfl).trans (by simp)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro p
    have hp : p = 0 := Subsingleton.elim p 0; subst hp
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro r
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    have hi : i = 0 := Fin.ext (by have := i.2; simp at this; omega)
    subst hi
    exact norm_le_pi_norm (jetSpaceOneCLM n η) r

/-- **Corollary 1.2 (`main.tex:104–112`)**: For any `n ≥ 1`, `0 < α < 1`, `0 < R₀`, any
`C^{1+α}` map `a : ℂ × (Fin n → ℂ) → (Fin n → ℂ)` on `D_{R₀} × ℂ^n`, and any `c : Fin n → ℂ`,
there exists `R₁ ∈ (0, R₀]` such that for every `0 < R ≤ R₁` there are infinitely many
`C^{1+α}(D_R)` solutions to `∂̄ u(z) = a(z, u(z))` with `u(0) = c`. -/
theorem corollary_1_2_first_order {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : ℂ × (Fin n → ℂ) → (Fin n → ℂ)}
    (ha_cd : ContDiffOn ℝ 1 a (closedBall (0 : ℂ) R₀ ×ˢ (Set.univ : Set (Fin n → ℂ))))
    (ha_hol : ∀ M : ℝ, 0 ≤ M →
      MemHolder α ((closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : Fin n → ℂ) M).domRestrict
        (fderivWithin ℝ a (closedBall (0 : ℂ) R₀ ×ˢ (Set.univ : Set (Fin n → ℂ))))))
    (c : Fin n → ℂ) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ R₀ ∧ ∀ R : ℝ, 0 < R → R ≤ R₁ →
      {u : ℂ → (Fin n → ℂ) |
        (∀ z ∉ closedBall (0 : ℂ) R, u z = 0) ∧
        (∀ r : Fin n, IsDiskCkAlpha 1 α R (fun z ↦ u z r)) ∧
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin n,
          conjWirtingerDerivOn (closedBall (0 : ℂ) R) (fun w ↦ u w r) z = a (z, u z) r) ∧
        u 0 = c}.Infinite := by
  let proj1 : JetInput 1 n →L[ℝ] ℂ × (Fin n → ℂ) :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap (jetSpaceOneCLM n)
  have hproj_norm : ∀ q : JetInput 1 n, ‖proj1 q‖ = ‖q‖ := fun q ↦ by
    simp [proj1, Prod.norm_def, norm_jetSpaceOneCLM]
  have hproj_op : ‖proj1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul, hproj_norm q]
  have hproj_maps : MapsTo proj1 (jetDomain 1 n R₀)
      (closedBall (0 : ℂ) R₀ ×ˢ (Set.univ : Set (Fin n → ℂ))) := fun q hq ↦
    ⟨mem_jetDomain_iff.mp hq, mem_univ _⟩
  let a_jet : JetInput 1 n → (Fin n → ℂ) := fun q ↦ a (proj1 q)
  have ha_jet : IsRhsC1Alpha 1 n α R₀ a_jet := by
    have huΩ := uniqueDiffOn_jetDomain (m := 1) (n := n) hR₀
    have ha_diff := ha_cd.differentiableOn one_ne_zero
    have hchain : ∀ q ∈ jetDomain 1 n R₀,
        fderivWithin ℝ a_jet (jetDomain 1 n R₀) q =
          (fderivWithin ℝ a (closedBall (0 : ℂ) R₀ ×ˢ Set.univ) (proj1 q)).comp proj1 :=
      fun q hq ↦ ((ha_diff (proj1 q) (hproj_maps hq)).hasFDerivWithinAt.comp q
        proj1.hasFDerivAt.hasFDerivWithinAt hproj_maps).fderivWithin (huΩ q hq)
    refine isRhsC1Alpha_iff.mpr ⟨ha_cd.comp (proj1.contDiff.contDiffOn.of_le le_top) hproj_maps,
      fun M hM ↦ ?_⟩
    set K := closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace 1 n) M
    set K' := closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : Fin n → ℂ) M
    have hproj_K : MapsTo proj1 K K' := fun q hq ↦
      ⟨hq.1, by rw [mem_closedBall_zero_iff]; change ‖jetSpaceOneCLM n q.2‖ ≤ M
                rw [norm_jetSpaceOneCLM]; exact mem_closedBall_zero_iff.mp hq.2⟩
    set H : ℝ≥0 := nnHolderNorm α (K'.domRestrict
      (fderivWithin ℝ a (closedBall (0 : ℂ) R₀ ×ˢ (Set.univ : Set (Fin n → ℂ)))))
    have hhw : HolderOnWith H α (fderivWithin ℝ a_jet (jetDomain 1 n R₀)) K :=
      HolderOnWith.of_dist_le fun q₁ hq₁ q₂ hq₂ ↦ by
        rw [dist_eq_norm, hchain q₁ (mem_jetDomain_iff.mpr hq₁.1),
          hchain q₂ (mem_jetDomain_iff.mpr hq₂.1), ← ContinuousLinearMap.sub_comp]
        have h1 : ‖(fderivWithin ℝ a (closedBall (0 : ℂ) R₀ ×ˢ Set.univ) (proj1 q₁) -
            fderivWithin ℝ a (closedBall (0 : ℂ) R₀ ×ˢ Set.univ) (proj1 q₂)).comp proj1‖ ≤
            ‖fderivWithin ℝ a (closedBall (0 : ℂ) R₀ ×ˢ Set.univ) (proj1 q₁) -
              fderivWithin ℝ a (closedBall (0 : ℂ) R₀ ×ˢ Set.univ) (proj1 q₂)‖ * 1 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hproj_op (norm_nonneg _))
        rw [mul_one] at h1
        have h2 := (ha_hol M hM).holderWith.dist_le
          (⟨proj1 q₁, hproj_K hq₁⟩ : K') (⟨proj1 q₂, hproj_K hq₂⟩ : K')
        simp only [domRestrict_apply, dist_eq_norm, Subtype.dist_eq, ← map_sub, hproj_norm] at h2
        exact h1.trans (by simpa [H, dist_eq_norm] using h2)
    exact (HolderWith.restrict_iff.mpr hhw).memHolder
  obtain ⟨R₁, hR₁_pos, hR₁_le, hmain⟩ :=
    theorem_1_1_local_existence (μ := 0) (ν := 1) (m := 1) (n := n) rfl le_rfl hn hα0 hα1 hR₀
      ha_jet (fun _ _ _ ↦ c)
  refine ⟨R₁, hR₁_pos, hR₁_le, fun R hR hRR₁ ↦ (hmain R hR hRR₁).mono ?_⟩
  rintro u ⟨hsupp, hreg, hpde, hinit⟩
  refine ⟨hsupp, hreg, fun z hz r ↦ ?_, funext fun r ↦ ?_⟩
  · have heq := hpde z hz r
    rw [wirtingerIter_zero_one] at heq
    have hproj_jet : proj1 (z, jetEval (closedBall (0 : ℂ) R) 1 n u z) = (z, u z) := by
      ext
      · rfl
      · simp [proj1, jetSpaceOneCLM, jetEval_apply, wirtingerIter_zero_zero]
    simpa [a_jet, hproj_jet] using heq
  · simpa [wirtingerIter_zero_zero] using hinit 0 0 (by omega) r

/-- Concrete non-vacuity sanity check: Corollary 1.2 applies to the nonlinear scalar PDE
`∂̄ u(z) = u(z)^2` with `u(0) = 1`, `α = 1/2`, and `R₀ = 1`. -/
theorem nonvacuity_dbar_sq_example :
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ 1 ∧ ∀ R : ℝ, 0 < R → R ≤ R₁ →
      {u : ℂ → (Fin 1 → ℂ) |
        (∀ z ∉ closedBall (0 : ℂ) R, u z = 0) ∧
        (∀ r : Fin 1, IsDiskCkAlpha 1 α R (fun z ↦ u z r)) ∧
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin 1,
          conjWirtingerDerivOn (closedBall (0 : ℂ) R) (fun w ↦ u w r) z = (u z r) ^ 2) ∧
        u 0 = fun _ ↦ 1}.Infinite := by
  intro α
  let a : ℂ × (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun q r ↦ (q.2 r) ^ 2
  have ha_smooth : ContDiff ℝ ⊤ a := contDiff_pi.mpr fun r ↦ (contDiff_pi.mp contDiff_snd r).pow 2
  have huΩ : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1 ×ˢ (Set.univ : Set (Fin 1 → ℂ))) :=
    (uniqueDiffOn_closedBall_zero zero_lt_one).prod uniqueDiffOn_univ
  refine corollary_1_2_first_order (n := 1) le_rfl (α := α)
    (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) < 1; norm_num)
    zero_lt_one (a := a) (ha_smooth.contDiffOn.of_le le_top) (fun M _ ↦ ?_) (fun _ ↦ 1)
  have hdom : (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : Fin 1 → ℂ) M).domRestrict
      (fderivWithin ℝ a (closedBall (0 : ℂ) 1 ×ˢ Set.univ)) =
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : Fin 1 → ℂ) M).domRestrict (fderiv ℝ a) := by
    funext ⟨q, hq⟩
    exact (ha_smooth.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (huΩ q ⟨hq.1, mem_univ _⟩)
  rw [hdom]
  exact memHolder_of_contDiff_closedBall_prod (by change (1 / 2 : ℝ) ≤ 1; norm_num) zero_le_one
    ((ha_smooth.of_le le_top : ContDiff ℝ (1 + 1 : WithTop ℕ∞) a).fderiv_right (by norm_num))

/-- Concrete non-vacuity sanity check for higher-order coupled systems (`m = 2`, `n = 2`):
Theorem 1.1 applies to the nonlinear second-order system
`∂ ∂̄ u₀(z) = u₁(z)^2 + ∂ u₀(z)`, `∂ ∂̄ u₁(z) = ∂̄ u₀(z) * u₁(z)` with `u(0) = (1, 2)`,
`∂ u(0) = (3, 0)`, `∂̄ u(0) = (0, 4)`, `α = 1/2`, and `R₀ = 1`. -/
theorem nonvacuity_second_order_system_example :
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let a : JetInput 2 2 → (Fin 2 → ℂ) :=
      fun q ↦ ![q.2 0 1 0 ^ 2 + q.2 1 0 1, q.2 1 0 0 * q.2 0 1 0]
    let c : (i j : ℕ) → i + j < 2 → (Fin 2 → ℂ) := fun i j _ ↦
      if i = 0 ∧ j = 0 then ![1, 2]
      else if i = 1 ∧ j = 0 then ![3, 0]
      else ![0, 4]
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ 1 ∧ ∀ R : ℝ, 0 < R → R ≤ R₁ →
      {u : ℂ → (Fin 2 → ℂ) |
        (∀ z ∉ closedBall (0 : ℂ) R, u z = 0) ∧
        (∀ r : Fin 2, IsDiskCkAlpha 2 α R (fun z ↦ u z r)) ∧
        (∀ z ∈ closedBall (0 : ℂ) R, ∀ r : Fin 2,
          wirtingerIter (closedBall (0 : ℂ) R) 1 1 (fun w ↦ u w r) z =
            a (z, jetEval (closedBall (0 : ℂ) R) 2 2 u z) r) ∧
        (∀ i j : ℕ, (hij : i + j < 2) → ∀ r : Fin 2,
          wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ u w r) 0 = c i j hij r)}.Infinite := by
  intro α a c
  have hcoord : ∀ (p : Fin 2) (j : Fin 2) (i : Fin (p.1 + 1)),
      ContDiff ℝ ⊤ (fun q : JetInput 2 2 ↦ q.2 p j i) := fun p j i ↦
    ((contDiff_pi.mp ((contDiff_pi.mp ((contDiff_pi.mp contDiff_snd) p)) j)) i)
  have ha_smooth : ContDiff ℝ ⊤ a := contDiff_pi.mpr fun r ↦ by
    fin_cases r
    · exact ((hcoord 0 1 0).pow 2).add (hcoord 1 0 1)
    · exact (hcoord 1 0 0).mul (hcoord 0 1 0)
  have huΩ : UniqueDiffOn ℝ (jetDomain 2 2 1) :=
    uniqueDiffOn_jetDomain (m := 2) (n := 2) zero_lt_one
  have ha_reg : IsRhsC1Alpha 2 2 α 1 a := by
    refine isRhsC1Alpha_iff.mpr ⟨ha_smooth.contDiffOn.of_le le_top, fun M _ ↦ ?_⟩
    have hdom : (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : JetSpace 2 2) M).domRestrict
        (fderivWithin ℝ a (jetDomain 2 2 1)) =
        (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : JetSpace 2 2) M).domRestrict (fderiv ℝ a) := by
      funext ⟨q, hq⟩
      exact (ha_smooth.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (huΩ q (mem_jetDomain_iff.mpr hq.1))
    rw [hdom]
    exact memHolder_of_contDiff_closedBall_prod (by change (1 / 2 : ℝ) ≤ 1; norm_num) zero_le_one
      ((ha_smooth.of_le le_top : ContDiff ℝ (1 + 1 : WithTop ℕ∞) a).fderiv_right (by norm_num))
  exact theorem_1_1_local_existence (μ := 1) (ν := 1) (m := 2) (n := 2) rfl (by norm_num)
    (by norm_num) (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) < 1; norm_num)
    zero_lt_one ha_reg c

end FirstOrderAndNonVacuity

end Papers.arxiv_2206_08314
