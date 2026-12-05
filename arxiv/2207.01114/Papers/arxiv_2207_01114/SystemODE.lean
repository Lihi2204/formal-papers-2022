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

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2207_01114.FirstOrder

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Bounds for First-Order Linear ODE Systems with Constant Coefficients

Formalization of Section 4.3 (`section:ode-system`) and Appendix C
(`appendix:system-lambda=0-proof`) of `arXiv:2207.01114v1` for `u' + A u = f` on `ℂ^n` with the
`p`-norm (`1 ≤ p ≤ ∞`) via Jordan normal form `J = M⁻¹ A M`.

## Main declarations

- `jordanErrH`, `jordanErrHSum`: `h_k(t; λ)` and `H_k(t; λ)` (`eq:h-H-definition`), recurrence,
  uniform `∑_{j=1}^k λ^{-j}` bounds, and `λ → 0` limit (`appendix:system-lambda=0-proof`).
- `jordanBlock_error_le_of_pos`, `jordanBlock_error_le_of_zero`: single Jordan block bounds for
  `λ > 0` (`eq:system-lambda>0`) and `λ = 0` (`eq:system-lambda=0`).
- `matLpNorm`, `matCondLp`, `diagMatrixUnit`, `matCondRLp`, `piLp_norm_le_rpow_card_mul_sup`:
  matrix `p`-norm, `cond(M)`, right-diagonal-scaled `cond^R(M)`, and `L^p` coordinate bound.
- `systemODE_abs_error_le`, `systemODE_abs_error_isBigO`,
  `exists_jordanNormalMatrix_systemODE_abs_error_le`, `systemODE_abs_error_le_condR`:
  Section 4.3 Proposition (`eq:system-v-bound`, `eq:system-u-bound`).
- `systemODE_twoByTwo_witness`, `errata_jordan_right_diag_counterexample`: `2 × 2` Jordan-block
  non-vacuity witness and right-diagonal-scaling counterexample.

## Source correspondence

- `section:ode-system` (`eq:system`–`eq:system-u-bound`, Proposition) and
  `appendix:system-lambda=0-proof` in `main.tex`.

## Implementation notes

`eq:h-H-definition` and `appendix:system-lambda=0-proof` contain a repeated-index typo
`∑_{j=1}^k h_k` for `H_k(t; λ)`; we formalize `∑_{j=1}^k h_j(t; λ)` and include the
diagonalizability guard `(hr1 : ∀ k : Fin m, r k = 1)` in `systemODE_abs_error_le_condR`. See
`Papers/arxiv-2207.01114/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2207_01114

open Complex MeasureTheory Filter Asymptotics
open scoped Topology intervalIntegral ENNReal NNReal Matrix

section JordanErrorFunctions

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Jordan chain error kernel `h_k(t; λ)`:
`h_k(t; λ) = λ⁻ᵏ (1 - (∑_{j=0}^{k-1} λʲ (t - t₀)ʲ / j!) exp(λ (t₀ - t)))`. -/
noncomputable def jordanErrH (k : ℕ) (lam t₀ t : ℝ) : ℝ :=
  (1 / lam ^ k) *
    (1 - (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
      Real.exp (lam * (t₀ - t)))

/-- Definitional expansion of `jordanErrH`. -/
theorem jordanErrH_def (k : ℕ) (lam t₀ t : ℝ) :
    jordanErrH k lam t₀ t =
      (1 / lam ^ k) *
        (1 - (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
          Real.exp (lam * (t₀ - t))) := by
  rfl

/-- At `k = 0`, `jordanErrH 0 lam t₀ t = 1`. -/
@[simp]
theorem jordanErrH_zero_eq (lam t₀ t : ℝ) : jordanErrH 0 lam t₀ t = 1 := by
  simp [jordanErrH_def]

/-- At `k = 1`, `jordanErrH 1 lam t₀ t = (1 - exp(λ (t₀ - t))) / λ`. -/
theorem jordanErrH_one_eq (lam t₀ t : ℝ) :
    jordanErrH 1 lam t₀ t = (1 - Real.exp (lam * (t₀ - t))) / lam := by
  simp [jordanErrH_def, div_eq_mul_inv, mul_comm]

/-- Cumulative Jordan chain error kernel `H_k(t; λ) = ∑_{j=1}^k h_j(t; λ)`. -/
noncomputable def jordanErrHSum (k : ℕ) (lam t₀ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, jordanErrH j lam t₀ t

/-- Definitional expansion of `jordanErrHSum`. -/
theorem jordanErrHSum_def (k : ℕ) (lam t₀ t : ℝ) :
    jordanErrHSum k lam t₀ t = ∑ j ∈ Finset.Icc 1 k, jordanErrH j lam t₀ t := by
  rfl

/-- At `k = 0`, the empty sum `jordanErrHSum 0 lam t₀ t` equals `0`. -/
@[simp]
theorem jordanErrHSum_zero (lam t₀ t : ℝ) : jordanErrHSum 0 lam t₀ t = 0 := by
  simp [jordanErrHSum_def]

/-- Step relation `H_{k+1}(t; λ) = H_k(t; λ) + h_{k+1}(t; λ)`. -/
theorem jordanErrHSum_succ (k : ℕ) (lam t₀ t : ℝ) :
    jordanErrHSum (k + 1) lam t₀ t = jordanErrHSum k lam t₀ t + jordanErrH (k + 1) lam t₀ t := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [jordanErrHSum_def, hIcc, Finset.sum_insert (by simp), add_comm, jordanErrHSum_def]

/-- At `k = 1`, `H_1(t; λ) = (1 - exp(λ (t₀ - t))) / λ`. -/
theorem jordanErrHSum_one_eq (lam t₀ t : ℝ) :
    jordanErrHSum 1 lam t₀ t = (1 - Real.exp (lam * (t₀ - t))) / lam := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, jordanErrHSum_succ, jordanErrHSum_zero, zero_add,
    jordanErrH_one_eq]

private lemma hasDerivAt_taylorPoly (k : ℕ) (lam t₀ τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        lam ^ j * (x - t₀) ^ j / (j.factorial : ℝ))
      (lam * ∑ j ∈ Finset.range k, lam ^ j * (τ - t₀) ^ j / (j.factorial : ℝ)) τ := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun x : ℝ ↦ lam ^ j * (x - t₀) ^ j / (j.factorial : ℝ))
        (if j = 0 then 0 else lam * (lam ^ (j - 1) * (τ - t₀) ^ (j - 1) /
          ((j - 1).factorial : ℝ))) τ := by
    intro j _
    cases j with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const τ (1 : ℝ)
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : HasDerivAt (fun x : ℝ ↦ x - t₀) 1 τ := by
        simpa using (hasDerivAt_id τ).sub_const t₀
      have hpow : HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (τ - t₀) ^ m * 1) τ := hsub.pow (m + 1)
      refine ((hpow.const_mul (lam ^ (m + 1))).div_const (((m + 1).factorial : ℕ) : ℝ)).congr_deriv
        ?_
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, pow_succ']
      field_simp [hm1]
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp [Finset.mul_sum]

/-- Integrating factor recurrence for `jordanErrH`:
`exp(-λ t) ∫_{t₀}^t exp(λ τ) h_k(τ; λ) dτ = h_{k+1}(t; λ)` for `λ ≠ 0`. -/
theorem exp_neg_mul_integral_jordanErrH (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (t₀ t : ℝ) :
    Real.exp (-lam * t) * (∫ τ in t₀..t, Real.exp (lam * τ) * jordanErrH k lam t₀ τ) =
      jordanErrH (k + 1) lam t₀ t := by
  let P : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.range (k + 1), lam ^ j * (x - t₀) ^ j / (j.factorial : ℝ)
  let G : ℝ → ℝ := fun x ↦
    (1 / lam ^ (k + 1)) * (Real.exp (lam * x) - P x * Real.exp (lam * t₀))
  have hintegrand : ∀ τ : ℝ, Real.exp (lam * τ) * jordanErrH k lam t₀ τ =
      (1 / lam ^ k) * (Real.exp (lam * τ) -
        (∑ j ∈ Finset.range k, lam ^ j * (τ - t₀) ^ j / (j.factorial : ℝ)) *
          Real.exp (lam * t₀)) := by
    intro τ
    rw [jordanErrH_def]
    have hexp : Real.exp (lam * τ) * Real.exp (lam * (t₀ - τ)) = Real.exp (lam * t₀) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (lam * τ) *
          ((1 / lam ^ k) *
            (1 - (∑ j ∈ Finset.range k, lam ^ j * (τ - t₀) ^ j / (j.factorial : ℝ)) *
              Real.exp (lam * (t₀ - τ))))
          = (1 / lam ^ k) *
              (Real.exp (lam * τ) -
                (∑ j ∈ Finset.range k, lam ^ j * (τ - t₀) ^ j / (j.factorial : ℝ)) *
                  (Real.exp (lam * τ) * Real.exp (lam * (t₀ - τ)))) := by ring
      _ = (1 / lam ^ k) *
            (Real.exp (lam * τ) -
              (∑ j ∈ Finset.range k, lam ^ j * (τ - t₀) ^ j / (j.factorial : ℝ)) *
                Real.exp (lam * t₀)) := by rw [hexp]
  have hG_deriv : ∀ τ ∈ Set.uIcc t₀ t,
      HasDerivAt G (Real.exp (lam * τ) * jordanErrH k lam t₀ τ) τ := by
    intro τ _
    have hexp1 : HasDerivAt (fun x : ℝ ↦ lam * x) lam τ := by
      simpa using (hasDerivAt_id τ).const_mul lam
    have hexp2 : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (Real.exp (lam * τ) * lam) τ :=
      (Real.hasDerivAt_exp (lam * τ)).comp τ hexp1
    have hdiff := hexp2.sub ((hasDerivAt_taylorPoly k lam t₀ τ).mul_const (Real.exp (lam * t₀)))
    refine (hdiff.const_mul (1 / lam ^ (k + 1))).congr_deriv ?_
    rw [hintegrand τ, pow_succ']
    field_simp [hlam]
  have hcont :
      IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * jordanErrH k lam t₀ τ) volume t₀ t := by
    have hc : Continuous (fun τ : ℝ ↦ Real.exp (lam * τ) * jordanErrH k lam t₀ τ) := by
      simp_rw [hintegrand]
      refine continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          ((continuous_finset_sum_real _ fun j _ ↦ ?_).mul continuous_const))
      exact (continuous_const.mul ((continuous_id.sub continuous_const).pow j)).div_const _
    exact hc.intervalIntegrable t₀ t
  have hGt₀ : G t₀ = 0 := by
    dsimp only [G, P]
    rw [Finset.sum_range_succ']
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hcont, hGt₀, sub_zero]
  dsimp only [G, P]
  rw [jordanErrH_def]
  have hexp_cancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hexp_shift : Real.exp (-lam * t) * Real.exp (lam * t₀) = Real.exp (lam * (t₀ - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-lam * t) *
        ((1 / lam ^ (k + 1)) *
          (Real.exp (lam * t) -
            (∑ j ∈ Finset.range (k + 1), lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
              Real.exp (lam * t₀)))
        = (1 / lam ^ (k + 1)) *
            (Real.exp (-lam * t) * Real.exp (lam * t) -
              (∑ j ∈ Finset.range (k + 1), lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
                (Real.exp (-lam * t) * Real.exp (lam * t₀))) := by ring
    _ = (1 / lam ^ (k + 1)) *
          (1 - (∑ j ∈ Finset.range (k + 1), lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
            Real.exp (lam * (t₀ - t))) := by rw [hexp_cancel, hexp_shift]

/-- Cumulative integrating factor recurrence for `jordanErrHSum`:
`exp(-λ t) ∫_{t₀}^t exp(λ τ) (1 + H_k(τ; λ)) dτ = H_{k+1}(t; λ)` for `λ ≠ 0`. -/
theorem exp_neg_mul_integral_one_add_jordanErrHSum (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (t₀ t : ℝ) :
    Real.exp (-lam * t) *
        (∫ τ in t₀..t, Real.exp (lam * τ) * (1 + jordanErrHSum k lam t₀ τ)) =
      jordanErrHSum (k + 1) lam t₀ t := by
  have hint_H : ∀ m : ℕ,
      IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * jordanErrH m lam t₀ τ) volume t₀ t := by
    intro m
    have hc : Continuous (fun τ : ℝ ↦ Real.exp (lam * τ) * jordanErrH m lam t₀ τ) := by
      unfold jordanErrH
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul (continuous_const.sub
          ((continuous_finset_sum_real _ fun j _ ↦ ?_).mul
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))))))
      exact (continuous_const.mul ((continuous_id.sub continuous_const).pow j)).div_const _
    exact hc.intervalIntegrable t₀ t
  induction k with
  | zero =>
    simp only [jordanErrHSum_zero, add_zero, mul_one]
    exact (exp_neg_mul_integral_exp_eq hlam).trans (jordanErrHSum_one_eq lam t₀ t).symm
  | succ k ih =>
    have hsplit : ∀ τ : ℝ,
        Real.exp (lam * τ) * (1 + jordanErrHSum (k + 1) lam t₀ τ) =
          Real.exp (lam * τ) * (1 + jordanErrHSum k lam t₀ τ) +
            Real.exp (lam * τ) * jordanErrH (k + 1) lam t₀ τ := by
      intro τ; rw [jordanErrHSum_succ]; ring
    have hint1 : IntervalIntegrable
        (fun τ ↦ Real.exp (lam * τ) * (1 + jordanErrHSum k lam t₀ τ)) volume t₀ t := by
      have hexp : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ)) volume t₀ t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable t₀ t
      have hsum : IntervalIntegrable
          (fun τ ↦ Real.exp (lam * τ) * jordanErrHSum k lam t₀ τ) volume t₀ t := by
        have hrew : (fun τ ↦ Real.exp (lam * τ) * jordanErrHSum k lam t₀ τ) =
            ∑ j ∈ Finset.Icc 1 k, fun τ ↦ Real.exp (lam * τ) * jordanErrH j lam t₀ τ := by
          ext τ; simp [jordanErrHSum_def, Finset.mul_sum]
        rw [hrew]
        exact IntervalIntegrable.sum (Finset.Icc 1 k) fun j _ ↦ hint_H j
      refine (hexp.add hsum).congr_ae (ae_of_all _ fun τ ↦ ?_)
      dsimp only; ring
    have hint_eq :
        ∫ τ in t₀..t, Real.exp (lam * τ) * (1 + jordanErrHSum (k + 1) lam t₀ τ) =
          (∫ τ in t₀..t, Real.exp (lam * τ) * (1 + jordanErrHSum k lam t₀ τ)) +
            (∫ τ in t₀..t, Real.exp (lam * τ) * jordanErrH (k + 1) lam t₀ τ) := by
      simp_rw [hsplit]
      exact intervalIntegral.integral_add hint1 (hint_H (k + 1))
    rw [hint_eq, mul_add, ih, exp_neg_mul_integral_jordanErrH (k + 1) hlam t₀ t,
      ← jordanErrHSum_succ]

/-- For `λ > 0` and `t₀ ≤ t`, `0 ≤ h_k(t; λ)`. -/
theorem jordanErrH_nonneg {k : ℕ} {lam t₀ t : ℝ} (hlam : 0 < lam) (ht : t₀ ≤ t) :
    0 ≤ jordanErrH k lam t₀ t := by
  rw [jordanErrH_def]
  have hx : 0 ≤ lam * (t - t₀) := mul_nonneg hlam.le (sub_nonneg.mpr ht)
  have hsum_le :
      (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) ≤
        Real.exp (lam * (t - t₀)) := by
    refine (le_of_eq ?_).trans (Real.sum_le_exp_of_nonneg hx k)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
  have hexp_eq : Real.exp (lam * (t₀ - t)) = (Real.exp (lam * (t - t₀)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hprod_le :
      (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
          Real.exp (lam * (t₀ - t)) ≤ 1 := by
    rw [hexp_eq]
    calc
      (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
          (Real.exp (lam * (t - t₀)))⁻¹
          ≤ Real.exp (lam * (t - t₀)) * (Real.exp (lam * (t - t₀)))⁻¹ :=
        mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hprod_le)

/-- For `k ≥ 1`, `λ > 0`, and `t₀ ≤ t`, `h_k(t; λ) < 1 / λ^k`. -/
theorem jordanErrH_lt_inv_pow {k : ℕ} (hk : 1 ≤ k) {lam t₀ t : ℝ} (hlam : 0 < lam) (ht : t₀ ≤ t) :
    jordanErrH k lam t₀ t < 1 / lam ^ k := by
  rw [jordanErrH_def]
  have hx : 0 ≤ lam * (t - t₀) := mul_nonneg hlam.le (sub_nonneg.mpr ht)
  have hsum_pos :
      0 < ∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ) := by
    have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hsplit := Finset.add_sum_erase (Finset.range k)
      (fun j ↦ lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) h0_mem
    have hrest_nonneg :
        0 ≤ ∑ j ∈ (Finset.range k).erase 0, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hnum : 0 ≤ (lam * (t - t₀)) ^ j := pow_nonneg hx j
      rw [mul_pow] at hnum
      exact div_nonneg hnum (Nat.cast_nonneg _)
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_div_one] at hsplit
    linarith
  have hlt1 :
      1 - (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
        Real.exp (lam * (t₀ - t)) < 1 := by
    linarith [mul_pos hsum_pos (Real.exp_pos (lam * (t₀ - t)))]
  calc
    (1 / lam ^ k) *
        (1 - (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) *
          Real.exp (lam * (t₀ - t)))
        < (1 / lam ^ k) * 1 := mul_lt_mul_of_pos_left hlt1 (by positivity)
    _ = 1 / lam ^ k := mul_one _

/-- For `λ > 0` and `t₀ ≤ t`, `0 ≤ H_k(t; λ)`. -/
theorem jordanErrHSum_nonneg {k : ℕ} {lam t₀ t : ℝ} (hlam : 0 < lam) (ht : t₀ ≤ t) :
    0 ≤ jordanErrHSum k lam t₀ t :=
  Finset.sum_nonneg fun _ _ ↦ jordanErrH_nonneg hlam ht

/-- For `k ≥ 1`, `λ > 0`, and `t₀ ≤ t`, `H_k(t; λ) < ∑_{j=1}^k 1 / λ^j`. -/
theorem jordanErrHSum_lt_sum_inv_pow {k : ℕ} (hk : 1 ≤ k) {lam t₀ t : ℝ} (hlam : 0 < lam)
    (ht : t₀ ≤ t) :
    jordanErrHSum k lam t₀ t < ∑ j ∈ Finset.Icc 1 k, 1 / lam ^ j := by
  rw [jordanErrHSum_def]
  exact Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩ fun j hj ↦
    jordanErrH_lt_inv_pow (Finset.mem_Icc.mp hj).1 hlam ht

/-- For all `k : ℕ`, `λ > 0`, and `t₀ ≤ t`, `H_k(t; λ) ≤ ∑_{j=1}^k 1 / λ^j`. -/
theorem jordanErrHSum_le_sum_inv_pow {k : ℕ} {lam t₀ t : ℝ} (hlam : 0 < lam) (ht : t₀ ≤ t) :
    jordanErrHSum k lam t₀ t ≤ ∑ j ∈ Finset.Icc 1 k, 1 / lam ^ j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (jordanErrHSum_lt_sum_inv_pow hk hlam ht).le

/-- Punctured zero-damping limit for `h_k`: for `k ≥ 1`,
`lim_{λ → 0} h_k(t; λ) = (t - t₀)^k / k!`. -/
theorem tendsto_jordanErrH_zero {k : ℕ} (_hk : 1 ≤ k) (t₀ t : ℝ) :
    Tendsto (fun lam ↦ jordanErrH k lam t₀ t) (𝓝[≠] 0)
      (𝓝 ((t - t₀) ^ k / (k.factorial : ℝ))) := by
  let d : ℝ := t - t₀
  let R : ℝ → ℝ := fun lam ↦
    (1 / lam ^ k) * (Real.exp (lam * d) -
      ∑ j ∈ Finset.range (k + 1), (lam * d) ^ j / (j.factorial : ℝ))
  have hdecomp : ∀ᶠ lam in 𝓝[≠] (0 : ℝ),
      jordanErrH k lam t₀ t = Real.exp (-(lam * d)) * (d ^ k / (k.factorial : ℝ) + R lam) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam ≠ 0)
    rw [jordanErrH_def]
    have hexp_arg : Real.exp (lam * (t₀ - t)) = Real.exp (-(lam * d)) := by
      congr 1; dsimp only [d]; ring
    have hsum_eq :
        (∑ j ∈ Finset.range k, lam ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) =
          ∑ j ∈ Finset.range k, (lam * d) ^ j / (j.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [d]; rw [mul_pow]
    have hexp_one : Real.exp (-(lam * d)) * Real.exp (lam * d) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpow_cancel : (1 / lam ^ k) * ((lam * d) ^ k / (k.factorial : ℝ)) =
        d ^ k / (k.factorial : ℝ) := by
      rw [mul_pow]
      have hlam_pow : lam ^ k ≠ 0 := pow_ne_zero k hlam
      field_simp [hlam_pow]
    rw [hexp_arg, hsum_eq]
    dsimp only [R]
    rw [Finset.sum_range_succ _ k]
    calc
      (1 / lam ^ k) *
          (1 - (∑ j ∈ Finset.range k, (lam * d) ^ j / (j.factorial : ℝ)) *
            Real.exp (-(lam * d)))
          = (1 / lam ^ k) *
              (Real.exp (-(lam * d)) * Real.exp (lam * d) -
                (∑ j ∈ Finset.range k, (lam * d) ^ j / (j.factorial : ℝ)) *
                  Real.exp (-(lam * d))) := by rw [hexp_one]
      _ = Real.exp (-(lam * d)) *
            ((1 / lam ^ k) * ((lam * d) ^ k / (k.factorial : ℝ)) +
              (1 / lam ^ k) * (Real.exp (lam * d) -
                ((∑ j ∈ Finset.range k, (lam * d) ^ j / (j.factorial : ℝ)) +
                  (lam * d) ^ k / (k.factorial : ℝ)))) := by ring
      _ = Real.exp (-(lam * d)) *
            (d ^ k / (k.factorial : ℝ) +
              (1 / lam ^ k) * (Real.exp (lam * d) -
                ((∑ j ∈ Finset.range k, (lam * d) ^ j / (j.factorial : ℝ)) +
                  (lam * d) ^ k / (k.factorial : ℝ)))) := by rw [hpow_cancel]
  have hR_tendsto : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
    let C : ℝ := |d| ^ (k + 1) / ((k + 1).factorial : ℝ) * 2
    have hlin : Tendsto (fun lam : ℝ ↦ |lam| * C) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun lam : ℝ ↦ |lam| * C) (𝓝 0) (𝓝 (|0| * C)) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlin
    have hev_small : ∀ᶠ lam : ℝ in 𝓝[≠] 0, |lam * d| / ((k + 1).succ : ℝ) ≤ 1 / 2 := by
      have ht_small : Tendsto (fun lam : ℝ ↦ |lam * d| / ((k + 1).succ : ℝ)) (𝓝 0) (𝓝 0) := by
        have h0 : Tendsto (fun lam : ℝ ↦ |lam * d| / ((k + 1).succ : ℝ)) (𝓝 0)
            (𝓝 (|0 * d| / ((k + 1).succ : ℝ))) :=
          ((continuous_abs.comp (continuous_id.mul continuous_const)).div_const _).tendsto 0
        simpa using h0
      exact (ht_small.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hev_small] with lam (hlam : lam ≠ 0) hsmall
    have hcomplex_small : ‖((lam * d : ℝ) : ℂ)‖ / (k + 1).succ ≤ 1 / 2 := by
      simpa [Complex.norm_real] using hsmall
    have hexp_bd := Complex.exp_bound' (n := k + 1) hcomplex_small
    have hreal_bd :
        |Real.exp (lam * d) - ∑ j ∈ Finset.range (k + 1), (lam * d) ^ j / (j.factorial : ℝ)| ≤
          |lam * d| ^ (k + 1) / ((k + 1).factorial : ℝ) * 2 := by
      have hcast :
          ‖Complex.exp ((lam * d : ℝ) : ℂ) -
              ∑ j ∈ Finset.range (k + 1), ((lam * d : ℝ) : ℂ) ^ j / (j.factorial : ℂ)‖ =
            |Real.exp (lam * d) -
              ∑ j ∈ Finset.range (k + 1), (lam * d) ^ j / (j.factorial : ℝ)| := by
        norm_cast
      rw [← hcast]
      simpa [Complex.norm_real] using hexp_bd
    dsimp only [R, C]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_pow]
    have hlam_pow_pos : 0 < |lam| ^ k := pow_pos (abs_pos.mpr hlam) k
    calc
      (1 / |lam| ^ k) *
          |Real.exp (lam * d) - ∑ j ∈ Finset.range (k + 1), (lam * d) ^ j / (j.factorial : ℝ)|
          ≤ (1 / |lam| ^ k) * (|lam * d| ^ (k + 1) / ((k + 1).factorial : ℝ) * 2) :=
        mul_le_mul_of_nonneg_left hreal_bd (by positivity)
      _ = |lam| * (|d| ^ (k + 1) / ((k + 1).factorial : ℝ) * 2) := by
        rw [abs_mul, mul_pow, pow_succ']
        field_simp [hlam_pow_pos.ne']
  have hexp_tendsto : Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * d))) (𝓝[≠] 0) (𝓝 1) := by
    have h0 : Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * d))) (𝓝 0) (𝓝 (Real.exp (-(0 * d)))) :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hprod :
      Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * d)) * (d ^ k / (k.factorial : ℝ) + R lam))
        (𝓝[≠] 0) (𝓝 ((t - t₀) ^ k / (k.factorial : ℝ))) := by
    simpa [d] using hexp_tendsto.mul (tendsto_const_nhds.add hR_tendsto)
  exact hprod.congr' (hdecomp.mono fun _ h ↦ h.symm)

/-- Punctured zero-damping limit for `H_k`:
`lim_{λ → 0} H_k(t; λ) = ∑_{j=1}^k (t - t₀)^j / j!`. -/
theorem tendsto_jordanErrHSum_zero (k : ℕ) (t₀ t : ℝ) :
    Tendsto (fun lam ↦ jordanErrHSum k lam t₀ t) (𝓝[≠] 0)
      (𝓝 (∑ j ∈ Finset.Icc 1 k, (t - t₀) ^ j / (j.factorial : ℝ))) := by
  simp_rw [jordanErrHSum_def]
  exact tendsto_finset_sum_real (Finset.Icc 1 k) fun j hj ↦
    tendsto_jordanErrH_zero (Finset.mem_Icc.mp hj).1 t₀ t

end JordanErrorFunctions

section JordanBlockErrorBounds

private lemma upperJordanBlock_mulVec_apply (r : ℕ) (c : ℂ) (w : Fin r → ℂ) (i : Fin r) :
    (Matrix.upperJordanBlock r c *ᵥ w) i =
      c * w i + if h : (i : ℕ) + 1 < r then w ⟨(i : ℕ) + 1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : (i : ℕ) + 1 < r
  · simp only [h, ↓reduceDIte]
    let i₁ : Fin r := ⟨(i : ℕ) + 1, h⟩
    have hne : i ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₁]; omega)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin r ↦ Matrix.upperJordanBlock r c i j * w j) (Finset.mem_univ i)
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i)
      (fun j : Fin r ↦ Matrix.upperJordanBlock r c i j * w j)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase i₁,
        Matrix.upperJordanBlock r c i j * w j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [Matrix.upperJordanBlock_apply_of_ne r c hj0.symm
        (fun heq ↦ hj1 (Fin.ext heq)), zero_mul]
    rw [← hsplit, ← hsplit2, hrest, add_zero, Matrix.upperJordanBlock_apply_diag,
      Matrix.upperJordanBlock_apply_superdiag r c rfl, one_mul]
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.upperJordanBlock_apply_diag, add_zero]
    · intro j _ hji
      have := j.isLt
      rw [Matrix.upperJordanBlock_apply_of_ne r c hji.symm (by omega), zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))

/-- Jordan chain error bound for `λ > 0`: along a single `r × r` Jordan block with diagonal
`λ + i ω` (`λ > 0`), the `i`-th coordinate error satisfies
`‖v_i(t) - v*_i(t)‖ ≤ H_{r - i}(t; λ) δ ≤ (∑_{j=1}^{r-i} 1 / λ^j) δ`. -/
theorem jordanBlock_error_le_of_pos {r : ℕ} {t₀ t lam omega δ : ℝ} (ht : t₀ ≤ t)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) {v v' g vStar vStar' : ℝ → Fin r → ℂ}
    (hv_cont : ∀ i : Fin r, ContinuousOn (fun τ ↦ v τ i) (Set.Icc t₀ t))
    (hvStar_cont : ∀ i : Fin r, ContinuousOn (fun τ ↦ vStar τ i) (Set.Icc t₀ t))
    (hv : ∀ τ ∈ Set.Ioo t₀ t, ∀ i : Fin r, HasDerivAt (fun x ↦ v x i) (v' τ i) τ)
    (hvStar : ∀ τ ∈ Set.Ioo t₀ t, ∀ i : Fin r, HasDerivAt (fun x ↦ vStar x i) (vStar' τ i) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      vStar' τ + Matrix.upperJordanBlock r ((lam : ℂ) + Complex.I * (omega : ℂ)) *ᵥ vStar τ =
        g τ)
    (hic : v t₀ = vStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t, ∀ i : Fin r,
      ‖(v' τ + Matrix.upperJordanBlock r ((lam : ℂ) + Complex.I * (omega : ℂ)) *ᵥ v τ -
        g τ) i‖ ≤ δ)
    (hint : ∀ i : Fin r, IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (v' τ + Matrix.upperJordanBlock r ((lam : ℂ) + Complex.I * (omega : ℂ)) *ᵥ v τ -
          g τ) i) volume t₀ t) (i : Fin r) :
    ‖v t i - vStar t i‖ ≤ jordanErrHSum (r - (i : ℕ)) lam t₀ t * δ ∧
      jordanErrHSum (r - (i : ℕ)) lam t₀ t * δ ≤
        (∑ j ∈ Finset.Icc 1 (r - (i : ℕ)), 1 / lam ^ j) * δ := by
  let c : ℂ := (lam : ℂ) + Complex.I * (omega : ℂ)
  have hind : ∀ (m : ℕ) (i : Fin r), r - 1 - (i : ℕ) = m →
      ∀ s ∈ Set.Icc t₀ t, ‖v s i - vStar s i‖ ≤ jordanErrHSum (r - (i : ℕ)) lam t₀ s * δ := by
    intro m
    induction m with
    | zero =>
      intro i hm s hs
      have hi_last : ¬ (i : ℕ) + 1 < r := by have := i.isLt; omega
      have hr_sub : r - (i : ℕ) = 1 := by have := i.isLt; omega
      have hsol_i : ∀ τ ∈ Set.Ioo t₀ s, vStar' τ i + c * vStar τ i = g τ i := by
        intro τ hτ
        have h := congrFun (hsol τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩) i
        simp only [Pi.add_apply, upperJordanBlock_mulVec_apply, hi_last, ↓reduceDIte,
          add_zero] at h
        exact h
      have hres_i : ∀ τ ∈ Set.Ioc t₀ s, ‖v' τ i + c * v τ i - g τ i‖ ≤ δ := by
        intro τ hτ
        have h := hres τ ⟨hτ.1, hτ.2.trans hs.2⟩ i
        simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_last,
          ↓reduceDIte, add_zero] at h
        exact h
      have hint_i : IntervalIntegrable
          (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
            (v' τ i + c * v τ i - g τ i)) volume t₀ s := by
        have hrew :
            (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
              (v' τ i + c * v τ i - g τ i)) =
            (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
              (v' τ + Matrix.upperJordanBlock r c *ᵥ v τ - g τ) i) := by
          ext τ
          simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_last,
            ↓reduceDIte, add_zero]
        rw [hrew]
        exact (hint i).mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc hs))
      have hB_int : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * δ) volume t₀ s :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable t₀ s
      have hbound := norm_sub_le_integratingFactor_const hs.1
        ((hv_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        ((hvStar_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        (fun τ hτ ↦ hv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        (fun τ hτ ↦ hvStar τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        hsol_i (congrFun hic i) hres_i hint_i hB_int
      rwa [intervalIntegral.integral_mul_const, ← mul_assoc,
        exp_neg_mul_integral_exp_eq hlam.ne', ← jordanErrHSum_one_eq, ← hr_sub] at hbound
    | succ m ih =>
      intro i hm s hs
      have hi_lt : (i : ℕ) + 1 < r := by have := i.isLt; omega
      let i₁ : Fin r := ⟨(i : ℕ) + 1, hi_lt⟩
      have hm₁ : r - 1 - (i₁ : ℕ) = m := by dsimp [i₁]; omega
      have hr_sub₁ : r - (i₁ : ℕ) = m + 1 := by dsimp [i₁]; omega
      have hr_sub : r - (i : ℕ) = m + 2 := by have := i.isLt; omega
      let gEff : ℝ → ℂ := fun τ ↦ g τ i - vStar τ i₁
      have hsol_i : ∀ τ ∈ Set.Ioo t₀ s, vStar' τ i + c * vStar τ i = gEff τ := by
        intro τ hτ
        have h := congrFun (hsol τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩) i
        simp only [Pi.add_apply, upperJordanBlock_mulVec_apply, hi_lt, ↓reduceDIte] at h
        dsimp only [gEff, i₁]; linear_combination h
      have hres_i : ∀ τ ∈ Set.Ioc t₀ s,
          ‖v' τ i + c * v τ i - gEff τ‖ ≤ (1 + jordanErrHSum (m + 1) lam t₀ τ) * δ := by
        intro τ hτ
        have hτt : τ ∈ Set.Ioc t₀ t := ⟨hτ.1, hτ.2.trans hs.2⟩
        have hres0 := hres τ hτt i
        simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_lt,
          ↓reduceDIte] at hres0
        have hih := ih i₁ hm₁ τ ⟨hτt.1.le, hτt.2⟩
        rw [hr_sub₁] at hih
        have hrew : v' τ i + c * v τ i - gEff τ =
            (v' τ i + (c * v τ i + v τ i₁) - g τ i) + (vStar τ i₁ - v τ i₁) := by
          dsimp only [gEff]; ring
        rw [hrew]
        calc
          ‖(v' τ i + (c * v τ i + v τ i₁) - g τ i) + (vStar τ i₁ - v τ i₁)‖
              ≤ ‖v' τ i + (c * v τ i + v τ i₁) - g τ i‖ + ‖vStar τ i₁ - v τ i₁‖ :=
            norm_add_le _ _
          _ = ‖v' τ i + (c * v τ i + v τ i₁) - g τ i‖ + ‖v τ i₁ - vStar τ i₁‖ := by
            rw [norm_sub_rev (vStar τ i₁) (v τ i₁)]
          _ ≤ δ + jordanErrHSum (m + 1) lam t₀ τ * δ := add_le_add hres0 hih
          _ = (1 + jordanErrHSum (m + 1) lam t₀ τ) * δ := by ring
      have hint_i : IntervalIntegrable
          (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
            (v' τ i + c * v τ i - gEff τ)) volume t₀ s := by
        have hint1 := (hint i).mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc hs))
        have hcont2 : ContinuousOn
            (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
              (vStar τ i₁ - v τ i₁)) (Set.Icc t₀ s) :=
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).add
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.mul continuous_id))))).continuousOn.mul
            (((hvStar_cont i₁).mono (Set.Icc_subset_Icc_right hs.2)).sub
              ((hv_cont i₁).mono (Set.Icc_subset_Icc_right hs.2)))
        refine (hint1.add (hcont2.intervalIntegrable_of_Icc hs.1)).congr_ae
          (ae_of_all _ fun τ ↦ ?_)
        dsimp only [gEff]
        simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_lt, ↓reduceDIte]
        ring
      have hB_int : IntervalIntegrable
          (fun τ ↦ Real.exp (lam * τ) * ((1 + jordanErrHSum (m + 1) lam t₀ τ) * δ))
          volume t₀ s := by
        have hc : Continuous
            (fun τ : ℝ ↦ Real.exp (lam * τ) * ((1 + jordanErrHSum (m + 1) lam t₀ τ) * δ)) := by
          refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            ((continuous_const.add
              (continuous_finset_sum_real _ fun j _ ↦ ?_)).mul continuous_const)
          unfold jordanErrH
          exact continuous_const.mul (continuous_const.sub
            ((continuous_finset_sum_real _ fun l _ ↦
              (continuous_const.mul ((continuous_id.sub continuous_const).pow l)).div_const _).mul
              (Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id)))))
        exact hc.intervalIntegrable t₀ s
      have hbound := norm_sub_le_integratingFactor_const hs.1
        ((hv_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        ((hvStar_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        (fun τ hτ ↦ hv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        (fun τ hτ ↦ hvStar τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        hsol_i (congrFun hic i) hres_i hint_i hB_int
      have hint_assoc :
          (∫ τ in t₀..s, Real.exp (lam * τ) * ((1 + jordanErrHSum (m + 1) lam t₀ τ) * δ)) =
            (∫ τ in t₀..s, Real.exp (lam * τ) * (1 + jordanErrHSum (m + 1) lam t₀ τ)) * δ := by
        have hrew :
            (fun τ ↦ Real.exp (lam * τ) * ((1 + jordanErrHSum (m + 1) lam t₀ τ) * δ)) =
              (fun τ ↦ (Real.exp (lam * τ) * (1 + jordanErrHSum (m + 1) lam t₀ τ)) * δ) := by
          ext τ; ring
        rw [hrew, intervalIntegral.integral_mul_const]
      rwa [hint_assoc, ← mul_assoc,
        exp_neg_mul_integral_one_add_jordanErrHSum (m + 1) hlam.ne' t₀ s, ← hr_sub] at hbound
  exact ⟨hind (r - 1 - (i : ℕ)) i rfl t (Set.right_mem_Icc.mpr ht),
    mul_le_mul_of_nonneg_right (jordanErrHSum_le_sum_inv_pow hlam ht) hδ⟩

private lemma integral_one_add_taylorSum (m : ℕ) (t₀ s : ℝ) :
    (∫ τ in t₀..s, (1 + ∑ j ∈ Finset.Icc 1 m, (τ - t₀) ^ j / (j.factorial : ℝ))) =
      ∑ j ∈ Finset.Icc 1 (m + 1), (s - t₀) ^ j / (j.factorial : ℝ) := by
  have hrew : ∀ τ : ℝ,
      1 + ∑ j ∈ Finset.Icc 1 m, (τ - t₀) ^ j / (j.factorial : ℝ) =
        ∑ j ∈ Finset.range (m + 1), (τ - t₀) ^ j / (j.factorial : ℝ) := by
    intro τ
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
    congr 1
    have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  let F : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.range (m + 1), (x - t₀) ^ (j + 1) / ((j + 1).factorial : ℝ)
  have hF_deriv : ∀ τ ∈ Set.uIcc t₀ s,
      HasDerivAt F (1 + ∑ j ∈ Finset.Icc 1 m, (τ - t₀) ^ j / (j.factorial : ℝ)) τ := by
    intro τ _
    rw [hrew τ]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hsub : HasDerivAt (fun x : ℝ ↦ x - t₀) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const t₀
    have hpow : HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (τ - t₀) ^ j * 1) τ := hsub.pow (j + 1)
    refine (hpow.div_const (((j + 1).factorial : ℕ) : ℝ)).congr_deriv ?_
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (((j + 1).factorial : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    field_simp [hj1]
  have hcont : IntervalIntegrable
      (fun τ ↦ 1 + ∑ j ∈ Finset.Icc 1 m, (τ - t₀) ^ j / (j.factorial : ℝ)) volume t₀ s := by
    have hc : Continuous (fun τ : ℝ ↦ 1 + ∑ j ∈ Finset.Icc 1 m, (τ - t₀) ^ j / (j.factorial : ℝ)) :=
      continuous_const.add (continuous_finset_sum_real _ fun j _ ↦
        ((continuous_id.sub continuous_const).pow j).div_const _)
    exact hc.intervalIntegrable t₀ s
  have hFt₀ : F t₀ = 0 := by
    dsimp only [F]
    exact Finset.sum_eq_zero fun j _ ↦ by simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont, hFt₀, sub_zero]
  dsimp only [F]
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hj; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]

/-- Jordan chain error bound for `λ = 0`: along a single `r × r` Jordan block with diagonal `i ω`
(`λ = 0`), the `i`-th coordinate error satisfies
`‖v_i(t) - v*_i(t)‖ ≤ δ ∑_{j=1}^{r-i} (t - t₀)^j / j!`. -/
theorem jordanBlock_error_le_of_zero {r : ℕ} {t₀ t omega δ : ℝ} (ht : t₀ ≤ t)
    (_hδ : 0 ≤ δ) {v v' g vStar vStar' : ℝ → Fin r → ℂ}
    (hv_cont : ∀ i : Fin r, ContinuousOn (fun τ ↦ v τ i) (Set.Icc t₀ t))
    (hvStar_cont : ∀ i : Fin r, ContinuousOn (fun τ ↦ vStar τ i) (Set.Icc t₀ t))
    (hv : ∀ τ ∈ Set.Ioo t₀ t, ∀ i : Fin r, HasDerivAt (fun x ↦ v x i) (v' τ i) τ)
    (hvStar : ∀ τ ∈ Set.Ioo t₀ t, ∀ i : Fin r, HasDerivAt (fun x ↦ vStar x i) (vStar' τ i) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      vStar' τ + Matrix.upperJordanBlock r (Complex.I * (omega : ℂ)) *ᵥ vStar τ = g τ)
    (hic : v t₀ = vStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t, ∀ i : Fin r,
      ‖(v' τ + Matrix.upperJordanBlock r (Complex.I * (omega : ℂ)) *ᵥ v τ - g τ) i‖ ≤ δ)
    (hint : ∀ i : Fin r, IntervalIntegrable
      (fun τ ↦ Complex.exp (Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (v' τ + Matrix.upperJordanBlock r (Complex.I * (omega : ℂ)) *ᵥ v τ - g τ) i)
      volume t₀ t) (i : Fin r) :
    ‖v t i - vStar t i‖ ≤
      δ * ∑ j ∈ Finset.Icc 1 (r - (i : ℕ)), (t - t₀) ^ j / (j.factorial : ℝ) := by
  have hind : ∀ (m : ℕ) (i : Fin r), r - 1 - (i : ℕ) = m →
      ∀ s ∈ Set.Icc t₀ t,
        ‖v s i - vStar s i‖ ≤
          δ * ∑ j ∈ Finset.Icc 1 (r - (i : ℕ)), (s - t₀) ^ j / (j.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro i hm s hs
      have hi_last : ¬ (i : ℕ) + 1 < r := by have := i.isLt; omega
      have hr_sub : r - (i : ℕ) = 1 := by have := i.isLt; omega
      have hsol_i : ∀ τ ∈ Set.Ioo t₀ s,
          vStar' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * vStar τ i = g τ i := by
        intro τ hτ
        have h := congrFun (hsol τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩) i
        simp only [Pi.add_apply, upperJordanBlock_mulVec_apply, hi_last, ↓reduceDIte,
          add_zero] at h
        simpa using h
      have hres_i : ∀ τ ∈ Set.Ioc t₀ s,
          ‖v' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * v τ i - g τ i‖ ≤ δ := by
        intro τ hτ
        have h := hres τ ⟨hτ.1, hτ.2.trans hs.2⟩ i
        simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_last,
          ↓reduceDIte, add_zero] at h
        simpa using h
      have hint_i : IntervalIntegrable
          (fun τ ↦ Complex.exp ((((0 : ℝ) * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
            (v' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * v τ i - g τ i)) volume t₀ s := by
        have hrew :
            (fun τ ↦ Complex.exp ((((0 : ℝ) * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
              (v' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * v τ i - g τ i)) =
            (fun τ ↦ Complex.exp (Complex.I * ((omega * τ : ℝ) : ℂ)) *
              (v' τ + Matrix.upperJordanBlock r (Complex.I * (omega : ℂ)) *ᵥ v τ - g τ) i) := by
          ext τ
          simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_last,
            ↓reduceDIte, add_zero, Complex.ofReal_zero, zero_mul, zero_add]
        rw [hrew]
        exact (hint i).mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc hs))
      have hB_int : IntervalIntegrable (fun τ ↦ Real.exp ((0 : ℝ) * τ) * δ) volume t₀ s := by
        simp
      have hbound := norm_sub_le_integratingFactor_const hs.1
        ((hv_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        ((hvStar_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        (fun τ hτ ↦ hv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        (fun τ hτ ↦ hvStar τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        hsol_i (congrFun hic i) hres_i hint_i hB_int
      rw [hr_sub]
      simpa [mul_comm] using hbound
    | succ m ih =>
      intro i hm s hs
      have hi_lt : (i : ℕ) + 1 < r := by have := i.isLt; omega
      let i₁ : Fin r := ⟨(i : ℕ) + 1, hi_lt⟩
      have hm₁ : r - 1 - (i₁ : ℕ) = m := by dsimp [i₁]; omega
      have hr_sub₁ : r - (i₁ : ℕ) = m + 1 := by dsimp [i₁]; omega
      have hr_sub : r - (i : ℕ) = m + 2 := by have := i.isLt; omega
      let gEff : ℝ → ℂ := fun τ ↦ g τ i - vStar τ i₁
      have hsol_i : ∀ τ ∈ Set.Ioo t₀ s,
          vStar' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * vStar τ i = gEff τ := by
        intro τ hτ
        have h := congrFun (hsol τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩) i
        simp only [Pi.add_apply, upperJordanBlock_mulVec_apply, hi_lt, ↓reduceDIte] at h
        dsimp only [gEff, i₁]; simp only [Complex.ofReal_zero, zero_add]; linear_combination h
      have hres_i : ∀ τ ∈ Set.Ioc t₀ s,
          ‖v' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * v τ i - gEff τ‖ ≤
            δ * (1 + ∑ j ∈ Finset.Icc 1 (m + 1), (τ - t₀) ^ j / (j.factorial : ℝ)) := by
        intro τ hτ
        have hτt : τ ∈ Set.Ioc t₀ t := ⟨hτ.1, hτ.2.trans hs.2⟩
        have hres0 := hres τ hτt i
        simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_lt,
          ↓reduceDIte] at hres0
        have hih := ih i₁ hm₁ τ ⟨hτt.1.le, hτt.2⟩
        rw [hr_sub₁] at hih
        have hrew : v' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * v τ i - gEff τ =
            (v' τ i + (Complex.I * (omega : ℂ) * v τ i + v τ i₁) - g τ i) +
              (vStar τ i₁ - v τ i₁) := by
          dsimp only [gEff]; simp only [Complex.ofReal_zero, zero_add]; ring
        rw [hrew]
        calc
          ‖(v' τ i + (Complex.I * (omega : ℂ) * v τ i + v τ i₁) - g τ i) +
              (vStar τ i₁ - v τ i₁)‖
              ≤ ‖v' τ i + (Complex.I * (omega : ℂ) * v τ i + v τ i₁) - g τ i‖ +
                ‖vStar τ i₁ - v τ i₁‖ := norm_add_le _ _
          _ = ‖v' τ i + (Complex.I * (omega : ℂ) * v τ i + v τ i₁) - g τ i‖ +
                ‖v τ i₁ - vStar τ i₁‖ := by rw [norm_sub_rev (vStar τ i₁) (v τ i₁)]
          _ ≤ δ + δ * ∑ j ∈ Finset.Icc 1 (m + 1), (τ - t₀) ^ j / (j.factorial : ℝ) :=
            add_le_add hres0 hih
          _ = δ * (1 + ∑ j ∈ Finset.Icc 1 (m + 1), (τ - t₀) ^ j / (j.factorial : ℝ)) := by ring
      have hint_i : IntervalIntegrable
          (fun τ ↦ Complex.exp ((((0 : ℝ) * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
            (v' τ i + ((0 : ℝ) + Complex.I * (omega : ℂ)) * v τ i - gEff τ)) volume t₀ s := by
        have hint1 := (hint i).mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc hs))
        have hcont2 : ContinuousOn
            (fun τ ↦ Complex.exp (Complex.I * ((omega * τ : ℝ) : ℂ)) *
              (vStar τ i₁ - v τ i₁)) (Set.Icc t₀ s) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)))).continuousOn.mul
            (((hvStar_cont i₁).mono (Set.Icc_subset_Icc_right hs.2)).sub
              ((hv_cont i₁).mono (Set.Icc_subset_Icc_right hs.2)))
        refine (hint1.add (hcont2.intervalIntegrable_of_Icc hs.1)).congr_ae
          (ae_of_all _ fun τ ↦ ?_)
        dsimp only [gEff]
        simp only [Pi.sub_apply, Pi.add_apply, upperJordanBlock_mulVec_apply, hi_lt,
          ↓reduceDIte, Complex.ofReal_zero, zero_mul, zero_add]
        ring
      have hB_int : IntervalIntegrable
          (fun τ ↦ Real.exp ((0 : ℝ) * τ) *
            (δ * (1 + ∑ j ∈ Finset.Icc 1 (m + 1), (τ - t₀) ^ j / (j.factorial : ℝ))))
          volume t₀ s := by
        have hc : Continuous (fun τ : ℝ ↦ Real.exp ((0 : ℝ) * τ) *
            (δ * (1 + ∑ j ∈ Finset.Icc 1 (m + 1), (τ - t₀) ^ j / (j.factorial : ℝ)))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.mul (continuous_const.add (continuous_finset_sum_real _ fun j _ ↦
              ((continuous_id.sub continuous_const).pow j).div_const _)))
        exact hc.intervalIntegrable t₀ s
      have hbound := norm_sub_le_integratingFactor_const hs.1
        ((hv_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        ((hvStar_cont i).mono (Set.Icc_subset_Icc_right hs.2))
        (fun τ hτ ↦ hv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        (fun τ hτ ↦ hvStar τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩ i)
        hsol_i (congrFun hic i) hres_i hint_i hB_int
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul,
        intervalIntegral.integral_const_mul] at hbound
      rwa [integral_one_add_taylorSum (m + 1) t₀ s, ← hr_sub] at hbound
  exact hind (r - 1 - (i : ℕ)) i rfl t (Set.right_mem_Icc.mpr ht)

end JordanBlockErrorBounds

section SystemODEProposition

/-- Induced `L^p` operator norm of `M : Matrix (Fin n) (Fin n) ℂ` for `1 ≤ p ≤ ∞`. -/
noncomputable def matLpNorm {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖(Matrix.toLpLin p p M).toContinuousLinearMap‖

/-- Definitional expansion of `matLpNorm`. -/
theorem matLpNorm_def {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix (Fin n) (Fin n) ℂ) :
    matLpNorm p M = ‖(Matrix.toLpLin p p M).toContinuousLinearMap‖ := by
  rfl

/-- Nonnegativity of `matLpNorm`. -/
theorem matLpNorm_nonneg {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ matLpNorm p M :=
  norm_nonneg _

/-- Submultiplicativity of `matLpNorm` on vectors in `PiLp p (fun _ : Fin n ↦ ℂ)`. -/
theorem matLpNorm_mulVec_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ‖WithLp.toLp p (M *ᵥ x)‖ ≤ matLpNorm p M * ‖WithLp.toLp p x‖ := by
  have happ : (Matrix.toLpLin p p M).toContinuousLinearMap (WithLp.toLp p x) =
      WithLp.toLp p (M *ᵥ x) := by
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  rw [← happ, matLpNorm_def]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Induced `L^p` condition number `cond(M) = ‖M‖_p ‖M⁻¹‖_p` of an invertible complex matrix. -/
noncomputable def matCondLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) : ℝ :=
  matLpNorm p M.val * matLpNorm p M.inv

/-- Definitional expansion of `matCondLp`. -/
theorem matCondLp_def {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    matCondLp p M = matLpNorm p M.val * matLpNorm p M.inv := by
  rfl

/-- Nonnegativity of `matCondLp`. -/
theorem matCondLp_nonneg {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    0 ≤ matCondLp p M :=
  mul_nonneg (matLpNorm_nonneg p _) (matLpNorm_nonneg p _)

/-- Embed an invertible vector `d : (Fin n → ℂ)ˣ` as an invertible diagonal matrix. -/
noncomputable def diagMatrixUnit {n : ℕ} (d : (Fin n → ℂ)ˣ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom d

/-- Definitional expansion of `diagMatrixUnit`. -/
theorem diagMatrixUnit_def {n : ℕ} (d : (Fin n → ℂ)ˣ) :
    diagMatrixUnit d = Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom d := by
  rfl

/-- Underlying matrix of `diagMatrixUnit d`. -/
@[simp]
theorem diagMatrixUnit_val {n : ℕ} (d : (Fin n → ℂ)ˣ) :
    (diagMatrixUnit d).val = Matrix.diagonal d.val := by
  rfl

/-- Inverse matrix of `diagMatrixUnit d`. -/
theorem diagMatrixUnit_inv {n : ℕ} (d : (Fin n → ℂ)ˣ) :
    (diagMatrixUnit d).inv = Matrix.diagonal d.inv := by
  rfl

/-- Right-diagonal-scaled optimal condition number
`cond^R(M) = inf_{D diagonal invertible} cond(M D)`. -/
noncomputable def matCondRLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) : ℝ :=
  sInf { c : ℝ | ∃ d : (Fin n → ℂ)ˣ, c = matCondLp p (M * diagMatrixUnit d) }

/-- Definitional expansion of `matCondRLp`. -/
theorem matCondRLp_def {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    matCondRLp p M =
      sInf { c : ℝ | ∃ d : (Fin n → ℂ)ˣ, c = matCondLp p (M * diagMatrixUnit d) } := by
  rfl

/-- `matCondRLp p M` is at most `matCondLp p (M * diagMatrixUnit d)` for every invertible diagonal
factor `d`. -/
theorem matCondRLp_le_matCondLp_mul_diag {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : (Fin n → ℂ)ˣ) :
    matCondRLp p M ≤ matCondLp p (M * diagMatrixUnit d) := by
  rw [matCondRLp_def]
  refine csInf_le ⟨0, ?_⟩ ⟨d, rfl⟩
  rintro c ⟨d', rfl⟩
  exact matCondLp_nonneg p _

/-- `matCondRLp p M` is bounded above by the unscaled condition number `matCondLp p M`. -/
theorem matCondRLp_le_matCondLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    matCondRLp p M ≤ matCondLp p M := by
  have h := matCondRLp_le_matCondLp_mul_diag p M 1
  have h1 : diagMatrixUnit (1 : (Fin n → ℂ)ˣ) = 1 := map_one _
  rwa [h1, mul_one] at h

/-- Nonnegativity of `matCondRLp`. -/
theorem matCondRLp_nonneg {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    0 ≤ matCondRLp p M := by
  rw [matCondRLp_def]
  refine Real.sInf_nonneg ?_
  rintro c ⟨d, rfl⟩
  exact matCondLp_nonneg p _

/-- If every coordinate of `x : PiLp p (fun _ : Fin n ↦ ℂ)` (`1 ≤ p ≤ ∞`) satisfies `‖x i‖ ≤ C`
with `0 ≤ C`, then `‖x‖ ≤ n^{(1/p).toReal} * C`. -/
theorem piLp_norm_le_rpow_card_mul_sup {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : PiLp p (fun _ : Fin n ↦ ℂ)) {C : ℝ} (hC : 0 ≤ C) (hx : ∀ i : Fin n, ‖x i‖ ≤ C) :
    ‖x‖ ≤ (n : ℝ) ^ (1 / p).toReal * C := by
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [PiLp.norm_eq_ciSup]
    simp only [ENNReal.div_top, ENNReal.toReal_zero, Real.rpow_zero, one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hC]
    · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact ciSup_le hx
  · have hp_one : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le hp_one).ne' hp_top
    rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_div, ENNReal.toReal_one]
    have hsum : ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤ (n : ℝ) * C ^ p.toReal := by
      calc
        ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤ ∑ _i : Fin n, C ^ p.toReal :=
          Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp_pos.le
        _ = (n : ℝ) * C ^ p.toReal := by simp
    calc
      (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ ((n : ℝ) * C ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hsum (by positivity)
      _ = (n : ℝ) ^ (1 / p.toReal) * (C ^ p.toReal) ^ (1 / p.toReal) :=
        Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hC _)
      _ = (n : ℝ) ^ (1 / p.toReal) * C := by
        rw [← Real.rpow_mul hC, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma hasDerivAt_mulVec_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    {w w' : ℝ → Fin n → ℂ} {τ : ℝ}
    (hw : ∀ j : Fin n, HasDerivAt (fun x ↦ w x j) (w' τ j) τ) (a : Fin n) :
    HasDerivAt (fun x ↦ (B *ᵥ w x) a) ((B *ᵥ w' τ) a) τ := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hw j).const_mul (B a j)

private lemma continuousOn_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_mulVec_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    {w : ℝ → Fin n → ℂ} {s : Set ℝ}
    (hw : ∀ j : Fin n, ContinuousOn (fun x ↦ w x j) s) (a : Fin n) :
    ContinuousOn (fun x ↦ (B *ᵥ w x) a) s := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finset_sum_complex _ fun j _ ↦ continuousOn_const.mul (hw j)

private lemma jordanNormalMatrix_mulVec_block {m n : ℕ} (r : Fin m → ℕ) (μ : Fin m → ℂ)
    (hsum : ∑ k, r k = n) (w : Fin n → ℂ) (k : Fin m) (i : Fin (r k)) :
    let e : (Σ k : Fin m, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
    (Matrix.jordanNormalMatrix r μ hsum *ᵥ w) (e ⟨k, i⟩) =
      (Matrix.upperJordanBlock (r k) (μ k) *ᵥ (fun j ↦ w (e ⟨k, j⟩))) i := by
  intro e
  rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Matrix.jordanNormalMatrix r μ hsum
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) * w (e ⟨k, j⟩) =
      Matrix.upperJordanBlock (r k) (μ k) i j * w (e ⟨k, j⟩)
    rw [Matrix.jordanNormalMatrix_apply_same]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change Matrix.jordanNormalMatrix r μ hsum
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k', j⟩)) * w (e ⟨k', j⟩) = 0
    rw [Matrix.jordanNormalMatrix_apply_ne r μ hsum hk'.symm, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ k))

/-- Uniform `L^p` absolute error bound for a constant-coefficient linear ODE system `u' + A u = f`
on `ℂ^n` with Jordan normal form `J = M⁻¹ A M = diag(J_1, ..., J_m)` where every eigenvalue `μ_k`
has strictly positive real part `Re(μ_k) > 0`: if `‖u'(τ) + A u(τ) - f(τ)‖_p ≤ ε` on `(t₀, t]`
and `u(t₀) = u*(t₀)`, then
`‖u(t) - u*(t)‖_p ≤ n^{1/p} (max_k ∑_{j=1}^{r_k} Re(μ_k)⁻ʲ) cond_p(M) ε`. -/
theorem systemODE_abs_error_le {n m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin m → ℕ} {μ : Fin m → ℂ} {hsum : ∑ k, r k = n}
    {M : (Matrix (Fin n) (Fin n) ℂ)ˣ}
    (hM : M.inv * A * M.val = Matrix.jordanNormalMatrix r μ hsum)
    (hpos : ∀ k : Fin m, 0 < (μ k).re)
    {t₀ t ε : ℝ} (ht : t₀ ≤ t) (hε : 0 ≤ ε)
    {u u' f uStar uStar' : ℝ → Fin n → ℂ}
    (hu_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ u τ a) (Set.Icc t₀ t))
    (huStar_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ uStar τ a) (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, ∀ a : Fin n, HasDerivAt (fun x ↦ u x a) (u' τ a) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, ∀ a : Fin n, HasDerivAt (fun x ↦ uStar x a) (uStar' τ a) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t, uStar' τ + A *ᵥ uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t, ‖WithLp.toLp p (u' τ + A *ᵥ u τ - f τ)‖ ≤ ε)
    (hint : ∀ (k : Fin m) (a : Fin n), IntervalIntegrable
      (fun τ ↦ Complex.exp (μ k * (τ : ℂ)) * (u' τ + A *ᵥ u τ - f τ) a) volume t₀ t) :
    ‖WithLp.toLp p (u t - uStar t)‖ ≤
      (n : ℝ) ^ (1 / p).toReal *
        ((Finset.univ.sup (fun k : Fin m ↦
          Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) *
        matCondLp p M * ε := by
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.jordanNormalMatrix r μ hsum
  let v : ℝ → Fin n → ℂ := fun τ ↦ M.inv *ᵥ u τ
  let v' : ℝ → Fin n → ℂ := fun τ ↦ M.inv *ᵥ u' τ
  let g : ℝ → Fin n → ℂ := fun τ ↦ M.inv *ᵥ f τ
  let vStar : ℝ → Fin n → ℂ := fun τ ↦ M.inv *ᵥ uStar τ
  let vStar' : ℝ → Fin n → ℂ := fun τ ↦ M.inv *ᵥ uStar' τ
  have hv_sol : ∀ τ ∈ Set.Ioo t₀ t, vStar' τ + J *ᵥ vStar τ = g τ := by
    intro τ hτ
    dsimp only [vStar', vStar, g, J]
    have hmul : (M.inv * A * M.val) *ᵥ (M.inv *ᵥ uStar τ) = M.inv *ᵥ (A *ᵥ uStar τ) := by
      rw [Matrix.mulVec_mulVec, mul_assoc (M.inv * A) M.val M.inv, M.val_inv, mul_one,
        ← Matrix.mulVec_mulVec]
    rw [← hM, hmul, ← Matrix.mulVec_add, hsol τ hτ]
  have hv_res_vec : ∀ τ : ℝ, v' τ + J *ᵥ v τ - g τ = M.inv *ᵥ (u' τ + A *ᵥ u τ - f τ) := by
    intro τ
    dsimp only [v', v, g, J]
    have hmul : (M.inv * A * M.val) *ᵥ (M.inv *ᵥ u τ) = M.inv *ᵥ (A *ᵥ u τ) := by
      rw [Matrix.mulVec_mulVec, mul_assoc (M.inv * A) M.val M.inv, M.val_inv, mul_one,
        ← Matrix.mulVec_mulVec]
    rw [← hM, hmul, ← Matrix.mulVec_add, ← Matrix.mulVec_sub]
  have hv_res_norm : ∀ τ ∈ Set.Ioc t₀ t,
      ‖WithLp.toLp p (v' τ + J *ᵥ v τ - g τ)‖ ≤ matLpNorm p M.inv * ε := by
    intro τ hτ
    rw [hv_res_vec τ]
    exact (matLpNorm_mulVec_le p M.inv _).trans
      (mul_le_mul_of_nonneg_left (hres τ hτ) (matLpNorm_nonneg p M.inv))
  let e : (Σ k : Fin m, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let Bmax : ℝ :=
    ((Finset.univ.sup (fun k : Fin m ↦
      Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ)
  have hv_coord : ∀ a : Fin n, ‖(v t - vStar t) a‖ ≤ Bmax * (matLpNorm p M.inv * ε) := by
    intro a
    obtain ⟨⟨k, i⟩, rfl⟩ := e.surjective a
    let vk : ℝ → Fin (r k) → ℂ := fun τ j ↦ v τ (e ⟨k, j⟩)
    let vk' : ℝ → Fin (r k) → ℂ := fun τ j ↦ v' τ (e ⟨k, j⟩)
    let gk : ℝ → Fin (r k) → ℂ := fun τ j ↦ g τ (e ⟨k, j⟩)
    let vStark : ℝ → Fin (r k) → ℂ := fun τ j ↦ vStar τ (e ⟨k, j⟩)
    let vStark' : ℝ → Fin (r k) → ℂ := fun τ j ↦ vStar' τ (e ⟨k, j⟩)
    have hμk : ((μ k).re : ℂ) + Complex.I * ((μ k).im : ℂ) = μ k := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im (μ k)
    have hsol_k : ∀ τ ∈ Set.Ioo t₀ t,
        vStark' τ + Matrix.upperJordanBlock (r k)
          (((μ k).re : ℂ) + Complex.I * ((μ k).im : ℂ)) *ᵥ vStark τ = gk τ := by
      intro τ hτ
      rw [hμk]; ext j; dsimp only [vStark', vStark, gk]
      rw [Pi.add_apply, ← jordanNormalMatrix_mulVec_block r μ hsum (vStar τ) k j]
      exact congrFun (hv_sol τ hτ) (e ⟨k, j⟩)
    have hres_k : ∀ τ ∈ Set.Ioc t₀ t, ∀ j : Fin (r k),
        ‖(vk' τ + Matrix.upperJordanBlock (r k)
          (((μ k).re : ℂ) + Complex.I * ((μ k).im : ℂ)) *ᵥ vk τ - gk τ) j‖ ≤
          matLpNorm p M.inv * ε := by
      intro τ hτ j
      rw [hμk]
      have hcoord_eq :
          (vk' τ + Matrix.upperJordanBlock (r k) (μ k) *ᵥ vk τ - gk τ) j =
            (v' τ + J *ᵥ v τ - g τ) (e ⟨k, j⟩) := by
        dsimp only [vk', vk, gk, J]
        rw [Pi.sub_apply, Pi.add_apply, Pi.sub_apply, Pi.add_apply,
          ← jordanNormalMatrix_mulVec_block r μ hsum (v τ) k j]
      rw [hcoord_eq]
      exact (PiLp.norm_apply_le (WithLp.toLp p (v' τ + J *ᵥ v τ - g τ)) (e ⟨k, j⟩)).trans
        (hv_res_norm τ hτ)
    have hint_k : ∀ j : Fin (r k), IntervalIntegrable
        (fun τ ↦ Complex.exp
          ((((μ k).re * τ : ℝ) : ℂ) + Complex.I * (((μ k).im * τ : ℝ) : ℂ)) *
          (vk' τ + Matrix.upperJordanBlock (r k)
            (((μ k).re : ℂ) + Complex.I * ((μ k).im : ℂ)) *ᵥ vk τ - gk τ) j) volume t₀ t := by
      intro j
      have hrew :
          (fun τ : ℝ ↦ Complex.exp
              ((((μ k).re * τ : ℝ) : ℂ) + Complex.I * (((μ k).im * τ : ℝ) : ℂ)) *
              (vk' τ + Matrix.upperJordanBlock (r k)
                (((μ k).re : ℂ) + Complex.I * ((μ k).im : ℂ)) *ᵥ vk τ - gk τ) j) =
            (fun τ : ℝ ↦ ∑ b : Fin n, M.inv (e ⟨k, j⟩) b *
              (Complex.exp (μ k * (τ : ℂ)) * (u' τ + A *ᵥ u τ - f τ) b)) := by
        ext τ
        have hexp_eq :
            Complex.exp ((((μ k).re * τ : ℝ) : ℂ) + Complex.I * (((μ k).im * τ : ℝ) : ℂ)) =
              Complex.exp (μ k * (τ : ℂ)) := by
          congr 1; conv_rhs => rw [← hμk]
          push_cast; ring
        have hcoord_eq :
            (vk' τ + Matrix.upperJordanBlock (r k)
              (((μ k).re : ℂ) + Complex.I * ((μ k).im : ℂ)) *ᵥ vk τ - gk τ) j =
              (M.inv *ᵥ (u' τ + A *ᵥ u τ - f τ)) (e ⟨k, j⟩) := by
          rw [hμk]; dsimp only [vk', vk, gk]
          rw [Pi.sub_apply, Pi.add_apply,
            ← jordanNormalMatrix_mulVec_block r μ hsum (v τ) k j]
          exact congrFun (hv_res_vec τ) (e ⟨k, j⟩)
        rw [hexp_eq, hcoord_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
      rw [hrew]
      have hsum_int := IntervalIntegrable.sum Finset.univ fun b _ ↦
        (hint k b).const_mul (M.inv (e ⟨k, j⟩) b)
      exact hsum_int.congr_ae (ae_of_all _ fun τ ↦ Finset.sum_apply τ Finset.univ _)
    have hic_k : vk t₀ = vStark t₀ := by
      ext j
      change (M.inv *ᵥ u t₀) (e ⟨k, j⟩) = (M.inv *ᵥ uStar t₀) (e ⟨k, j⟩)
      rw [hic]
    have hjb := jordanBlock_error_le_of_pos ht (hpos k)
      (mul_nonneg (matLpNorm_nonneg p M.inv) hε)
      (fun j ↦ continuousOn_mulVec_apply M.inv hu_cont (e ⟨k, j⟩))
      (fun j ↦ continuousOn_mulVec_apply M.inv huStar_cont (e ⟨k, j⟩))
      (fun τ hτ j ↦ hasDerivAt_mulVec_apply M.inv (hu τ hτ) (e ⟨k, j⟩))
      (fun τ hτ j ↦ hasDerivAt_mulVec_apply M.inv (huStar τ hτ) (e ⟨k, j⟩))
      hsol_k hic_k hres_k hint_k i
    have hsum_sub :
        ∑ j ∈ Finset.Icc 1 (r k - (i : ℕ)), 1 / (μ k).re ^ j ≤
          ∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
        fun j _ _ ↦ ?_
      have hk_pos : 0 < (μ k).re := hpos k; positivity
    have hle_Bmax : ∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j ≤ Bmax := by
      have hsup : Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j) ≤
          Finset.univ.sup fun k' : Fin m ↦
            Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k'), 1 / (μ k').re ^ j) :=
        Finset.le_sup
          (f := fun k' : Fin m ↦ Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k'), 1 / (μ k').re ^ j))
          (Finset.mem_univ k)
      have hsup_coe :
          ((Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j) : ℝ≥0) : ℝ) ≤ Bmax :=
        NNReal.coe_le_coe.mpr hsup
      have hnonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j := by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        have hk_pos : 0 < (μ k).re := hpos k; positivity
      rwa [Real.coe_toNNReal _ hnonneg] at hsup_coe
    calc
      ‖(v t - vStar t) (e ⟨k, i⟩)‖ = ‖vk t i - vStark t i‖ := rfl
      _ ≤ (∑ j ∈ Finset.Icc 1 (r k - (i : ℕ)), 1 / (μ k).re ^ j) * (matLpNorm p M.inv * ε) :=
        hjb.1.trans hjb.2
      _ ≤ Bmax * (matLpNorm p M.inv * ε) :=
        mul_le_mul_of_nonneg_right (hsum_sub.trans hle_Bmax)
          (mul_nonneg (matLpNorm_nonneg p M.inv) hε)
  have hv_norm :
      ‖WithLp.toLp p (v t - vStar t)‖ ≤
        (n : ℝ) ^ (1 / p).toReal * (Bmax * (matLpNorm p M.inv * ε)) :=
    piLp_norm_le_rpow_card_mul_sup p (WithLp.toLp p (v t - vStar t))
      (mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (matLpNorm_nonneg p M.inv) hε)) hv_coord
  have hu_eq : u t - uStar t = M.val *ᵥ (v t - vStar t) := by
    dsimp only [v, vStar]
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, M.val_inv, Matrix.one_mulVec]
  rw [hu_eq]
  calc
    ‖WithLp.toLp p (M.val *ᵥ (v t - vStar t))‖
        ≤ matLpNorm p M.val * ‖WithLp.toLp p (v t - vStar t)‖ :=
      matLpNorm_mulVec_le p M.val _
    _ ≤ matLpNorm p M.val *
          ((n : ℝ) ^ (1 / p).toReal * (Bmax * (matLpNorm p M.inv * ε))) :=
      mul_le_mul_of_nonneg_left hv_norm (matLpNorm_nonneg p M.val)
    _ = (n : ℝ) ^ (1 / p).toReal * Bmax * matCondLp p M * ε := by
      rw [matCondLp_def]; ring

/-- Asymptotic `L^p` error bound: when `Re(μ_k) > 0` for all Jordan blocks,
`‖u(t) - u*(t)‖_p = O(ε)` as `t → ∞`. -/
theorem systemODE_abs_error_isBigO {n m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin m → ℕ} {μ : Fin m → ℂ} {hsum : ∑ k, r k = n}
    {M : (Matrix (Fin n) (Fin n) ℂ)ˣ}
    (hM : M.inv * A * M.val = Matrix.jordanNormalMatrix r μ hsum)
    (hpos : ∀ k : Fin m, 0 < (μ k).re)
    {t₀ ε : ℝ} (hε : 0 ≤ ε)
    {u u' f uStar uStar' : ℝ → Fin n → ℂ}
    (hu_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ u τ a) (Set.Ici t₀))
    (huStar_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ uStar τ a) (Set.Ici t₀))
    (hu : ∀ τ, t₀ < τ → ∀ a : Fin n, HasDerivAt (fun x ↦ u x a) (u' τ a) τ)
    (huStar : ∀ τ, t₀ < τ → ∀ a : Fin n, HasDerivAt (fun x ↦ uStar x a) (uStar' τ a) τ)
    (hsol : ∀ τ, t₀ < τ → uStar' τ + A *ᵥ uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ, t₀ < τ → ‖WithLp.toLp p (u' τ + A *ᵥ u τ - f τ)‖ ≤ ε)
    (hint : ∀ t, t₀ ≤ t → ∀ (k : Fin m) (a : Fin n), IntervalIntegrable
      (fun τ ↦ Complex.exp (μ k * (τ : ℂ)) * (u' τ + A *ᵥ u τ - f τ) a) volume t₀ t) :
    (fun t ↦ ‖WithLp.toLp p (u t - uStar t)‖) =O[atTop] (fun _ ↦ ε) := by
  let K : ℝ := (n : ℝ) ^ (1 / p).toReal *
    ((Finset.univ.sup (fun k : Fin m ↦
      Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) *
    matCondLp p M
  refine isBigO_atTop_const_of_le (t₀ := t₀) (K := K) hε fun t ht ↦ ?_
  have hle := systemODE_abs_error_le p hM hpos ht hε
    (fun a ↦ (hu_cont a).mono Set.Icc_subset_Ici_self)
    (fun a ↦ (huStar_cont a).mono Set.Icc_subset_Ici_self)
    (fun τ hτ a ↦ hu τ hτ.1 a)
    (fun τ hτ a ↦ huStar τ hτ.1 a)
    (fun τ hτ ↦ hsol τ hτ.1)
    hic
    (fun τ hτ ↦ hres τ hτ.1)
    (hint t ht)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖WithLp.toLp p (u t - uStar t)‖ ≤ K * ε := hle
    _ = ε * K := mul_comm K ε

/-- Existence-form corollary combining `Matrix.exists_isSimilar_jordanNormalMatrix` over `ℂ`
with `systemODE_abs_error_le`. -/
theorem exists_jordanNormalMatrix_systemODE_abs_error_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (m : ℕ) (r : Fin m → ℕ) (μ : Fin m → ℂ) (hsum : ∑ k, r k = n)
      (M : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      (∀ k, 0 < r k) ∧
      M.inv * A * M.val = Matrix.jordanNormalMatrix r μ hsum ∧
      ((∀ k, 0 < (μ k).re) →
        ∀ {t₀ t ε : ℝ} (_ht : t₀ ≤ t) (_hε : 0 ≤ ε)
          {u u' f uStar uStar' : ℝ → Fin n → ℂ}
          (_hu_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ u τ a) (Set.Icc t₀ t))
          (_huStar_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ uStar τ a) (Set.Icc t₀ t))
          (_hu : ∀ τ ∈ Set.Ioo t₀ t, ∀ a : Fin n, HasDerivAt (fun x ↦ u x a) (u' τ a) τ)
          (_huStar : ∀ τ ∈ Set.Ioo t₀ t, ∀ a : Fin n,
            HasDerivAt (fun x ↦ uStar x a) (uStar' τ a) τ)
          (_hsol : ∀ τ ∈ Set.Ioo t₀ t, uStar' τ + A *ᵥ uStar τ = f τ)
          (_hic : u t₀ = uStar t₀)
          (_hres : ∀ τ ∈ Set.Ioc t₀ t, ‖WithLp.toLp p (u' τ + A *ᵥ u τ - f τ)‖ ≤ ε)
          (_hint : ∀ (k : Fin m) (a : Fin n), IntervalIntegrable
            (fun τ ↦ Complex.exp (μ k * (τ : ℂ)) * (u' τ + A *ᵥ u τ - f τ) a) volume t₀ t),
          ‖WithLp.toLp p (u t - uStar t)‖ ≤
            (n : ℝ) ^ (1 / p).toReal *
              ((Finset.univ.sup (fun k : Fin m ↦
                Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) *
              matCondLp p M * ε) := by
  obtain ⟨m, r, μ, hsum, hr, P, hP⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  have hP' : P⁻¹.inv * A * (P⁻¹).val = Matrix.jordanNormalMatrix r μ hsum := hP
  refine ⟨m, r, μ, hsum, P⁻¹, hr, hP', fun hpos _ _ _ ht hε u u' f uStar uStar' hu_cont
      huStar_cont hu huStar hsol hic hres hint ↦ ?_⟩
  exact systemODE_abs_error_le p hP' hpos ht hε hu_cont huStar_cont hu huStar hsol hic hres hint

/-- Diagonalizable right-scaling refinement: when every Jordan block has size `r k = 1`,
replacing `M` by `M D` for any invertible diagonal `D` preserves `J = M⁻¹ A M`, tightening
`cond_p(M)` to `cond_p^R(M)`. -/
theorem systemODE_abs_error_le_condR {n m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin m → ℕ} {μ : Fin m → ℂ} {hsum : ∑ k, r k = n}
    {M : (Matrix (Fin n) (Fin n) ℂ)ˣ}
    (hM : M.inv * A * M.val = Matrix.jordanNormalMatrix r μ hsum)
    (hr1 : ∀ k : Fin m, r k = 1)
    (hpos : ∀ k : Fin m, 0 < (μ k).re)
    {t₀ t ε : ℝ} (ht : t₀ ≤ t) (hε : 0 ≤ ε)
    {u u' f uStar uStar' : ℝ → Fin n → ℂ}
    (hu_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ u τ a) (Set.Icc t₀ t))
    (huStar_cont : ∀ a : Fin n, ContinuousOn (fun τ ↦ uStar τ a) (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, ∀ a : Fin n, HasDerivAt (fun x ↦ u x a) (u' τ a) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, ∀ a : Fin n, HasDerivAt (fun x ↦ uStar x a) (uStar' τ a) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t, uStar' τ + A *ᵥ uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t, ‖WithLp.toLp p (u' τ + A *ᵥ u τ - f τ)‖ ≤ ε)
    (hint : ∀ (k : Fin m) (a : Fin n), IntervalIntegrable
      (fun τ ↦ Complex.exp (μ k * (τ : ℂ)) * (u' τ + A *ᵥ u τ - f τ) a) volume t₀ t) :
    ‖WithLp.toLp p (u t - uStar t)‖ ≤
      (n : ℝ) ^ (1 / p).toReal *
        ((Finset.univ.sup (fun k : Fin m ↦
          Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) *
        matCondRLp p M * ε := by
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.jordanNormalMatrix r μ hsum
  let e : (Σ k : Fin m, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have hJ_diag : ∀ a b : Fin n, a ≠ b → J a b = 0 := by
    intro a b hab
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
    by_cases hk : k₁ = k₂
    · subst hk
      have hrk : r k₁ = 1 := hr1 k₁
      have hi_eq : i₁ = i₂ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
      exact False.elim (hab (congrArg e (by rw [hi_eq])))
    · exact Matrix.jordanNormalMatrix_apply_ne r μ hsum hk i₁ i₂
  have hJ_conj : ∀ d : (Fin n → ℂ)ˣ,
      (diagMatrixUnit d).inv * J * (diagMatrixUnit d).val = J := by
    intro d
    ext a b
    rw [diagMatrixUnit_inv, diagMatrixUnit_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : a = b
    · subst hab
      have hinv : d.inv a * d.val a = 1 := congrFun d.inv_val a
      calc
        d.inv a * J a a * d.val a = (d.inv a * d.val a) * J a a := by ring
        _ = J a a := by rw [hinv, one_mul]
    · rw [hJ_diag a b hab, mul_zero, zero_mul]
  let α : ℝ := (n : ℝ) ^ (1 / p).toReal *
    ((Finset.univ.sup (fun k : Fin m ↦
      Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) * ε
  have hα_nonneg : 0 ≤ α :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (NNReal.coe_nonneg _)) hε
  have hfor_d : ∀ d : (Fin n → ℂ)ˣ,
      ‖WithLp.toLp p (u t - uStar t)‖ ≤ α * matCondLp p (M * diagMatrixUnit d) := by
    intro d
    let Md : (Matrix (Fin n) (Fin n) ℂ)ˣ := M * diagMatrixUnit d
    have hMd : Md.inv * A * Md.val = J := by
      calc
        Md.inv * A * Md.val
            = ((diagMatrixUnit d).inv * M.inv) * A * (M.val * (diagMatrixUnit d).val) := rfl
        _ = (diagMatrixUnit d).inv * (M.inv * A * M.val) * (diagMatrixUnit d).val := by
          simp only [mul_assoc]
        _ = (diagMatrixUnit d).inv * J * (diagMatrixUnit d).val := by rw [hM]
        _ = J := hJ_conj d
    have hle := systemODE_abs_error_le p hMd hpos ht hε hu_cont huStar_cont hu huStar hsol hic
      hres hint
    calc
      ‖WithLp.toLp p (u t - uStar t)‖
          ≤ (n : ℝ) ^ (1 / p).toReal *
              ((Finset.univ.sup (fun k : Fin m ↦
                Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) *
              matCondLp p Md * ε := hle
      _ = α * matCondLp p (M * diagMatrixUnit d) := by dsimp only [α, Md]; ring
  rcases eq_or_lt_of_le hα_nonneg with hα0 | hαpos
  · have h0 := hfor_d 1
    rw [← hα0, zero_mul] at h0
    have hrhs_nonneg :
        0 ≤ (n : ℝ) ^ (1 / p).toReal *
          ((Finset.univ.sup (fun k : Fin m ↦
            Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) *
          matCondRLp p M * ε :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (NNReal.coe_nonneg _))
          (matCondRLp_nonneg p M))
        hε
    exact h0.trans hrhs_nonneg
  · have hdiv_le : ‖WithLp.toLp p (u t - uStar t)‖ / α ≤ matCondRLp p M := by
      rw [matCondRLp_def]
      refine le_csInf ⟨matCondLp p (M * diagMatrixUnit 1), 1, rfl⟩ ?_
      rintro c ⟨d, rfl⟩
      exact (div_le_iff₀ hαpos).mpr ((hfor_d d).trans_eq (mul_comm _ _))
    have hmul := (div_le_iff₀ hαpos).mp hdiv_le
    rw [mul_comm] at hmul
    calc
      ‖WithLp.toLp p (u t - uStar t)‖ ≤ α * matCondRLp p M := hmul
      _ = (n : ℝ) ^ (1 / p).toReal *
            ((Finset.univ.sup (fun k : Fin m ↦
              Real.toNNReal (∑ j ∈ Finset.Icc 1 (r k), 1 / (μ k).re ^ j)) : ℝ≥0) : ℝ) *
            matCondRLp p M * ε := by dsimp only [α]; ring

end SystemODEProposition

section Witnesses

private lemma hasDerivAt_witnessCoord (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - Complex.exp (-2 * (x : ℂ))) / 2)
      (Complex.exp (-2 * (τ : ℂ))) τ := by
  have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have harg : HasDerivAt (fun x : ℝ ↦ -2 * (x : ℂ)) (-2 : ℂ) τ := by
    simpa using hid.const_mul (-2 : ℂ)
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-2 * (x : ℂ)))
      ((-2 : ℂ) * Complex.exp (-2 * (τ : ℂ))) τ := by
    have h := (Complex.hasDerivAt_exp (-2 * (τ : ℂ))).scomp τ harg
    exact h.congr_deriv (smul_eq_mul _ _)
  refine (((hasDerivAt_const τ (1 : ℂ)).sub hexp).div_const (2 : ℂ)).congr_deriv ?_
  ring

/-- Non-vacuity witness on a nontrivial `2 × 2` upper Jordan block `A = upperJordanBlock 2 2`
with `p = ∞`, `t₀ = 0`, and `ε = 1`, verifying joint differentiability, initial condition,
`L^∞` residual bound, and explicit error bound. -/
theorem systemODE_twoByTwo_witness (t : ℝ) (ht : 0 ≤ t) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.upperJordanBlock 2 (2 : ℂ)
    let uStar : ℝ → Fin 2 → ℂ := fun _ ↦ 0
    let u : ℝ → Fin 2 → ℂ := fun x ↦ ![(1 - Complex.exp (-2 * (x : ℂ))) / 2, 0]
    let u' : ℝ → Fin 2 → ℂ := fun x ↦ ![Complex.exp (-2 * (x : ℂ)), 0]
    (∀ τ : ℝ, ∀ i : Fin 2, HasDerivAt (fun x ↦ u x i) (u' τ i) τ) ∧
      u 0 = uStar 0 ∧
      (∀ τ : ℝ, ‖WithLp.toLp ∞ (u' τ + A *ᵥ u τ)‖ ≤ 1) ∧
      ‖WithLp.toLp ∞ (u t - uStar t)‖ ≤ 1 / 2 := by
  intro A uStar u u'
  refine ⟨fun τ i ↦ ?_, ?_, fun τ ↦ ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_witnessCoord τ
    · exact hasDerivAt_const τ (0 : ℂ)
  · ext i; fin_cases i <;> simp [u, uStar]
  · have hres_eq : u' τ + A *ᵥ u τ = ![1, 0] := by
      ext i
      fin_cases i
      · dsimp only [Pi.add_apply, u', u, A]
        rw [upperJordanBlock_mulVec_apply]
        simp only [Nat.reduceAdd, Nat.lt_add_one, ↓reduceDIte,
          show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
          show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · dsimp only [Pi.add_apply, u', u, A]
        rw [upperJordanBlock_mulVec_apply]
        simp [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
    rw [hres_eq, PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> simp
  · have hdiff : u t - uStar t = ![(1 - Complex.exp (-2 * (t : ℂ))) / 2, 0] := by
      ext i; fin_cases i <;> simp [u, uStar]
    rw [hdiff, PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i
    · dsimp only [WithLp.ofLp_toLp]
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, Matrix.cons_val_zero]
      have hexp_eq : Complex.exp (-2 * (t : ℂ)) = ((Real.exp (-2 * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; ring_nf
      have hsub_eq : (1 : ℂ) - ((Real.exp (-2 * t) : ℝ) : ℂ) =
          (((1 - Real.exp (-2 * t)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp_eq, hsub_eq, Complex.norm_div, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs]
      have hpos : 0 < Real.exp (-2 * t) := Real.exp_pos _
      have hle1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp

/-- Right diagonal scaling fails to preserve a `2 × 2` non-diagonal Jordan block. -/
theorem errata_jordan_right_diag_counterexample :
    ∃ d : (Fin 2 → ℂ)ˣ,
      (diagMatrixUnit d).inv * Matrix.upperJordanBlock 2 (1 : ℂ) * (diagMatrixUnit d).val ≠
        Matrix.upperJordanBlock 2 (1 : ℂ) := by
  refine ⟨⟨![1, 2], ![1, (2 : ℂ)⁻¹], by ext i; fin_cases i <;> simp,
    by ext i; fin_cases i <;> simp⟩, fun h ↦ ?_⟩
  have h01 := congr_fun (congr_fun h 0) 1
  rw [diagMatrixUnit_inv, diagMatrixUnit_val, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.upperJordanBlock_apply_superdiag 2 (1 : ℂ) (i := 0) (j := 1) rfl] at h01
  simp at h01

end Witnesses

end Papers.arxiv_2207_01114
