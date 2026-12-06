module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.ShuffleSeries
public import PaperLib.Analysis.IntegralEquation.VolterraSeries.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace-Borel Transforms and Causal Iterated Volterra Integrals (Section 5)

Formalizes Section 5 (`\label{sec:response}`, lines 729–776) of Gowdridge, Dervilis, and Worden
(`arXiv:2209.05169v1`):

- `laplaceBorelKernel_zero_alpha`, `laplaceBorelKernel_one`, `laplaceBorelKernel_zero_param`,
  `hasDerivAt_laplaceBorelKernel_sub`, `iteratedDeriv_laplaceBorelKernel_sub`: algebraic and
  differential recurrence properties of the exponential-polynomial inverse Laplace-Borel kernel
  $f_a^\alpha(t) = \bigl(\sum_{j=0}^{\alpha-1} \binom{\alpha-1}{j} \frac{a^j t^j}{j!}\bigr) e^{at}$
  (Eq. 47, line 745).
- `laplaceBorelSeries_const_one`, `laplaceBorelSeries_pow_div_factorial`,
  `laplaceBorelSeries_laplaceBorelKernel`, `laplaceBorelSeries_cos`: all four rows of Table 1
  (`\label{tab:lap bor}`, lines 760–772), together with `erratum_table1_row3_binom` documenting the
  typographical binomial index swap $\binom{i}{n-1}$ vs $\binom{n-1}{i}$ in Table 1 line 767.
- `fliessVolterraProduct_zero`, `continuous_fliessVolterraProduct`,
  `continuous_fliessVolterraTail`, `fliessVolterraTail_zero_param`,
  `fliessVolterraProduct_singleton_eq_volterraConvLinear`: causal iterated Volterra integrals
  (Eq. 46 `\label{eq:it_volt}`) and their single-block reduction to
  `volterraConvLinear`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators TauCeti.WordSeries

/-! ### 1. Exponential-Polynomial Inverse Laplace-Borel Kernel (Eq. 47) -/

section LaplaceBorelKernel

private noncomputable def kbPoly (a : ℝ) (α : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range α,
    (Nat.choose (α - 1) j : ℝ) * (a ^ j * s ^ j / (j.factorial : ℝ))

private lemma laplaceBorelKernel_eq_kbPoly_mul_exp (a : ℝ) (α : ℕ) (s : ℝ) :
    laplaceBorelKernel a α s = kbPoly a α s * Real.exp (a * s) :=
  laplaceBorelKernel_def a α s

private lemma kbPoly_at_zero (a : ℝ) {α : ℕ} (hα : 1 ≤ α) :
    kbPoly a α 0 = 1 := by
  unfold kbPoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hα))

private lemma continuous_kbPoly (a : ℝ) (α : ℕ) : Continuous (kbPoly a α) := by
  unfold kbPoly
  induction Finset.range α using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      (Nat.choose (α - 1) j : ℝ) * (a ^ j * x ^ j / (j.factorial : ℝ))).add ih

private lemma contDiff_kbPoly (a : ℝ) (α : ℕ) : ContDiff ℝ ⊤ (kbPoly a α) := by
  unfold kbPoly
  refine ContDiff.sum fun j _ ↦ ?_
  fun_prop

private lemma continuous_laplaceBorelKernel (a : ℝ) (α : ℕ) :
    Continuous (laplaceBorelKernel a α) := by
  have heq : laplaceBorelKernel a α = fun s ↦ kbPoly a α s * Real.exp (a * s) :=
    funext fun s ↦ laplaceBorelKernel_eq_kbPoly_mul_exp a α s
  rw [heq]
  exact (continuous_kbPoly a α).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma contDiff_laplaceBorelKernel (a : ℝ) (α : ℕ) :
    ContDiff ℝ ⊤ (laplaceBorelKernel a α) := by
  have heq : laplaceBorelKernel a α = fun s ↦ kbPoly a α s * Real.exp (a * s) :=
    funext fun s ↦ laplaceBorelKernel_eq_kbPoly_mul_exp a α s
  rw [heq]
  exact (contDiff_kbPoly a α).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Vanishing of the inverse Laplace-Borel kernel at order `α = 0` (Eq. 47). -/
@[simp] theorem laplaceBorelKernel_zero_alpha (a t : ℝ) :
    laplaceBorelKernel a 0 t = 0 := by
  rw [laplaceBorelKernel_def]
  simp

/-- At order `α = 1`, the inverse Laplace-Borel kernel reduces to `Real.exp (a * t)`. -/
@[simp] theorem laplaceBorelKernel_one (a t : ℝ) :
    laplaceBorelKernel a 1 t = Real.exp (a * t) := by
  rw [laplaceBorelKernel_def]
  simp

/-- At parameter `a = 0` and order `1 ≤ α`, the inverse Laplace-Borel kernel equals `1`. -/
theorem laplaceBorelKernel_zero_param {α : ℕ} (hα : 1 ≤ α) (t : ℝ) :
    laplaceBorelKernel 0 α t = 1 := by
  rw [laplaceBorelKernel_def, zero_mul, Real.exp_zero, mul_one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hα))

private lemma kbPoly_succ_sub (a : ℝ) (m : ℕ) (s : ℝ) :
    kbPoly a (m + 2) s - kbPoly a (m + 1) s =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
  have h1 :
      kbPoly a (m + 2) s =
        (∑ j ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) (j + 1) : ℝ) *
            (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ))) + 1 := by
    unfold kbPoly
    rw [Finset.sum_range_succ']
    simp
  have h2 :
      kbPoly a (m + 1) s =
        (∑ j ∈ Finset.range m,
          (Nat.choose m (j + 1) : ℝ) *
            (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ))) + 1 := by
    unfold kbPoly
    rw [Finset.sum_range_succ']
    simp
  rw [h1, h2, add_sub_add_right_eq_sub]
  have hext :
      (∑ x ∈ Finset.range m,
        (Nat.choose m (x + 1) : ℝ) * (a ^ (x + 1) * s ^ (x + 1) / ((x + 1).factorial : ℝ))) =
      ∑ x ∈ Finset.range (m + 1),
        (Nat.choose m (x + 1) : ℝ) * (a ^ (x + 1) * s ^ (x + 1) / ((x + 1).factorial : ℝ)) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    simp
  rw [hext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hchoose : (Nat.choose (m + 1) (j + 1) : ℝ) - (Nat.choose m (j + 1) : ℝ) =
      (Nat.choose m j : ℝ) := by
    have hc : Nat.choose (m + 1) (j + 1) = Nat.choose m j + Nat.choose m (j + 1) :=
      Nat.choose_succ_succ' m j
    have hcr : (Nat.choose (m + 1) (j + 1) : ℝ) =
        (Nat.choose m j : ℝ) + (Nat.choose m (j + 1) : ℝ) := by exact_mod_cast hc
    linarith
  rw [← sub_mul, hchoose]

private lemma hasDerivAt_pow_real (t : ℝ) :
    ∀ n : ℕ, HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * t ^ (n - 1)) t
  | 0 => by simpa using hasDerivAt_const t (1 : ℝ)
  | n + 1 => by
    have ih := (hasDerivAt_pow_real t n).mul (hasDerivAt_id t)
    convert ih using 1
    · ext s
      rw [pow_succ]
      rfl
    · cases n with
      | zero => simp
      | succ k =>
        dsimp [id]
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring

private lemma hasDerivAt_kbPoly_sub (a : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ kbPoly a (m + 2) s - kbPoly a (m + 1) s)
      (a * kbPoly a (m + 1) t) t := by
  have hfn :
      (fun s ↦ kbPoly a (m + 2) s - kbPoly a (m + 1) s) =
      fun s ↦ ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ)) :=
    funext fun s ↦ kbPoly_succ_sub a m s
  rw [hfn]
  have hsum :
      HasDerivAt
        (fun s ↦ ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ)))
        (∑ j ∈ Finset.range (m + 1),
          a * ((Nat.choose m j : ℝ) * (a ^ j * t ^ j / (j.factorial : ℝ)))) t := by
    have hs :
        HasDerivAt
          (∑ j ∈ Finset.range (m + 1),
            fun s : ℝ ↦
              (Nat.choose m j : ℝ) * (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ)))
          (∑ j ∈ Finset.range (m + 1),
            a * ((Nat.choose m j : ℝ) * (a ^ j * t ^ j / (j.factorial : ℝ)))) t := by
      refine HasDerivAt.sum (𝕜 := ℝ) (F := ℝ) fun j _ ↦ ?_
      have hp := (hasDerivAt_const t
        ((Nat.choose m j : ℝ) * a ^ (j + 1) / ((j + 1).factorial : ℝ))).mul
        (hasDerivAt_pow_real t (j + 1))
      have h1 :
          (fun s : ℝ ↦ ((Nat.choose m j : ℝ) * a ^ (j + 1) / ((j + 1).factorial : ℝ)) *
            s ^ (j + 1)) =
          fun s : ℝ ↦
            (Nat.choose m j : ℝ) * (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        ext s
        ring
      have h2 :
          0 * t ^ (j + 1) +
            ((Nat.choose m j : ℝ) * a ^ (j + 1) / ((j + 1).factorial : ℝ)) *
              (((j + 1 : ℕ) : ℝ) * t ^ (j + 1 - 1)) =
          a * ((Nat.choose m j : ℝ) * (a ^ j * t ^ j / (j.factorial : ℝ))) := by
        simp only [zero_mul, zero_add, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
          pow_succ]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp
      convert hp using 1
      · ext s
        dsimp [Pi.mul_apply]
        ring
      · exact h2.symm
    have hpi :
        (fun s : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ))) =
        ∑ j ∈ Finset.range (m + 1),
          fun s : ℝ ↦
            (Nat.choose m j : ℝ) * (a ^ (j + 1) * s ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
      ext s
      simp
    rw [hpi]
    exact hs
  have hfactor :
      (∑ j ∈ Finset.range (m + 1),
        a * ((Nat.choose m j : ℝ) * (a ^ j * t ^ j / (j.factorial : ℝ)))) =
      a * kbPoly a (m + 1) t := by
    unfold kbPoly
    rw [Nat.add_sub_cancel, ← Finset.mul_sum]
  rwa [hfactor] at hsum

/-- First-derivative recurrence for consecutive inverse Laplace-Borel kernels:
$\frac{d}{dt}(f_a^{n+1}(t) - f_a^n(t)) = a\,f_a^{n+1}(t)$ for `1 ≤ n`. -/
theorem hasDerivAt_laplaceBorelKernel_sub (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (fun s ↦ laplaceBorelKernel a (n + 1) s - laplaceBorelKernel a n s)
      (a * laplaceBorelKernel a (n + 1) t) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hfn :
      (fun s ↦ laplaceBorelKernel a (m + 1 + 1) s - laplaceBorelKernel a (m + 1) s) =
      fun s ↦ (kbPoly a (m + 2) s - kbPoly a (m + 1) s) * Real.exp (a * s) := by
    ext s
    rw [laplaceBorelKernel_eq_kbPoly_mul_exp, laplaceBorelKernel_eq_kbPoly_mul_exp]
    ring
  rw [hfn]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * (a * 1)) t :=
    (Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  have hprod := (hasDerivAt_kbPoly_sub a m t).mul hexp
  have hval :
      (a * kbPoly a (m + 1) t) * Real.exp (a * t) +
        (kbPoly a (m + 2) t - kbPoly a (m + 1) t) * (Real.exp (a * t) * (a * 1)) =
      a * laplaceBorelKernel a (m + 1 + 1) t := by
    rw [laplaceBorelKernel_eq_kbPoly_mul_exp]
    ring
  rwa [hval] at hprod

/-- Higher-derivative recurrence at `t = 0` for consecutive inverse Laplace-Borel kernels:
$(f_a^{n+1})^{(k+1)}(0) - (f_a^n)^{(k+1)}(0) = a\,(f_a^{n+1})^{(k)}(0)$ for `1 ≤ n`. -/
theorem iteratedDeriv_laplaceBorelKernel_sub (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    iteratedDeriv (k + 1) (laplaceBorelKernel a (n + 1)) 0 -
      iteratedDeriv (k + 1) (laplaceBorelKernel a n) 0 =
      a * iteratedDeriv k (laplaceBorelKernel a (n + 1)) 0 := by
  let f : ℝ → ℝ := fun s ↦ laplaceBorelKernel a (n + 1) s - laplaceBorelKernel a n s
  have hsub :
      iteratedDeriv (k + 1) f 0 =
        iteratedDeriv (k + 1) (laplaceBorelKernel a (n + 1)) 0 -
          iteratedDeriv (k + 1) (laplaceBorelKernel a n) 0 :=
    iteratedDeriv_sub
      ((contDiff_laplaceBorelKernel a (n + 1)).contDiffAt.of_le le_top)
      ((contDiff_laplaceBorelKernel a n).contDiffAt.of_le le_top)
  have hderiv : deriv f = fun s ↦ a * laplaceBorelKernel a (n + 1) s :=
    funext fun s ↦ (hasDerivAt_laplaceBorelKernel_sub a hn s).deriv
  rw [← hsub, iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field]

end LaplaceBorelKernel

/-! ### 2. Table 1 Laplace-Borel Transform Pairs (`\label{tab:lap bor}`, lines 760–772) -/

section LaplaceBorelTable

private lemma iteratedDeriv_const_one_at_zero (k : ℕ) :
    iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun _ ↦ deriv_const _ (1 : ℝ)
    rw [hd]
    simp

/-- Table 1, Row 1 (line 765): the unit step function $x(t) = 1$ transforms to $1$. -/
theorem laplaceBorelSeries_const_one {X : Type*} (x₀ : X) [DecidableEq X] :
    laplaceBorelSeries x₀ (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
  ext w
  rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_one,
    iteratedDeriv_const_one_at_zero]
  by_cases hw : w = 1
  · subst hw
    simp
  · have hlen : w.toList.length ≠ 0 := fun h ↦
      hw (FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp h))
    simp [hw, hlen]

private lemma iteratedDeriv_pow_div_factorial_at_zero (n k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) 0 = if k = n then 1 else 0 := by
  have hfn :
      (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) =
      fun t : ℝ ↦ (n.factorial : ℝ)⁻¹ * (fun s : ℝ ↦ s ^ n) t := by
    ext t
    rw [div_eq_inv_mul]
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have hpos : 0 < n - k := Nat.sub_pos_of_lt hlt
    simp [Nat.ne_of_lt hlt, zero_pow (Nat.ne_of_gt hpos)]
  · have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [Nat.descFactorial_self, inv_mul_cancel₀ hfact]
  · simp [Nat.ne_of_gt hgt, Nat.descFactorial_of_lt hgt]

/-- Table 1, Row 2 (line 766): $t^n / n!$ transforms to $x_0^n$. -/
theorem laplaceBorelSeries_pow_div_factorial {X : Type*} (x₀ : X) [DecidableEq X] (n : ℕ) :
    laplaceBorelSeries x₀ (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) =
      (TauCeti.WordSeries.X x₀) ^ n := by
  ext w
  rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk, ← monomial_of_pow_one,
    TauCeti.WordSeries.coeff_monomial, iteratedDeriv_pow_div_factorial_at_zero]
  by_cases hwn : w = (FreeMonoid.of x₀) ^ n
  · subst hwn
    have hlen : ((FreeMonoid.of x₀) ^ n).toList.length = n := by
      rw [toList_of_pow, List.length_replicate]
    simp [hlen]
  · simp only [hwn, ↓reduceIte]
    split_ifs with hlen hlen2
    · exfalso
      apply hwn
      rw [hlen, hlen2]
    · rfl
    · rfl

private lemma laplaceBorelSeries_laplaceBorelKernel_one {X : Type*} (x₀ : X) [DecidableEq X]
    (a : ℝ) :
    laplaceBorelSeries x₀ (laplaceBorelKernel a 1) = resolvent a x₀ := by
  have hfn : laplaceBorelKernel a 1 = fun t ↦ Real.exp (a * t) :=
    funext fun t ↦ laplaceBorelKernel_one a t
  ext w
  rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk, resolvent_coeff, hfn,
    iteratedDeriv_exp_const_mul]
  dsimp only
  rw [mul_zero, Real.exp_zero, mul_one]

private lemma one_sub_smul_X_mul_laplaceBorelSeries_kernel {X : Type*} (x₀ : X) [DecidableEq X]
    (a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (1 - a • TauCeti.WordSeries.X x₀) * laplaceBorelSeries x₀ (laplaceBorelKernel a (m + 1)) =
      laplaceBorelSeries x₀ (laplaceBorelKernel a m) := by
  ext w
  rw [sub_mul, one_mul, sub_eq_add_neg, TauCeti.WordSeries.coeff_add,
    TauCeti.WordSeries.coeff_neg, smul_mul_assoc, TauCeti.WordSeries.coeff_smul, smul_eq_mul,
    coeff_X_mul, ← sub_eq_add_neg]
  cases hw : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.toListEquiv.injective hw
    subst hw1
    rw [laplaceBorelSeries_def, laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk,
      TauCeti.WordSeries.coeff_mk]
    simp only [FreeMonoid.toList_one, List.length_nil, pow_zero, ↓reduceIte, iteratedDeriv_zero,
      mul_zero, sub_zero]
    rw [laplaceBorelKernel_eq_kbPoly_mul_exp, laplaceBorelKernel_eq_kbPoly_mul_exp,
      kbPoly_at_zero a (by omega), kbPoly_at_zero a hm]
  | cons y rest =>
    have hweq : w = FreeMonoid.of y * FreeMonoid.ofList rest := by
      apply FreeMonoid.toListEquiv.injective
      change w.toList = (FreeMonoid.of y * FreeMonoid.ofList rest).toList
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        FreeMonoid.toList_ofList, hw]
    by_cases hyx : y = x₀
    · subst hyx
      simp only [↓reduceIte]
      have hwlen : w.toList.length = rest.length + 1 := by simp [hw]
      have hrestlen : (FreeMonoid.ofList rest).toList.length = rest.length := by simp
      rw [laplaceBorelSeries_def, laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk,
        TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_mk, hwlen, hrestlen]
      have hcond :
          w = (FreeMonoid.of y) ^ (rest.length + 1) ↔
            FreeMonoid.ofList rest = (FreeMonoid.of y) ^ rest.length := by
        rw [hweq, pow_succ', mul_right_inj]
      by_cases hpow : FreeMonoid.ofList rest = (FreeMonoid.of y) ^ rest.length
      · have hpow' : w = (FreeMonoid.of y) ^ (rest.length + 1) := hcond.mpr hpow
        simp only [hpow, hpow', ↓reduceIte]
        linarith [iteratedDeriv_laplaceBorelKernel_sub a hm rest.length]
      · have hpow' : w ≠ (FreeMonoid.of y) ^ (rest.length + 1) := fun h ↦ hpow (hcond.mp h)
        simp [hpow, hpow']
    · simp only [hyx, ↓reduceIte, mul_zero, sub_zero]
      have hne_pow : w ≠ (FreeMonoid.of x₀) ^ w.toList.length := by
        intro h
        have hl := congrArg FreeMonoid.toList h
        rw [hw, toList_of_pow, List.length_cons, List.replicate_succ, List.cons.injEq] at hl
        exact hyx hl.1
      rw [laplaceBorelSeries_def, laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk,
        TauCeti.WordSeries.coeff_mk]
      simp [hne_pow]

/-- Table 1, Row 3 (line 767): $f_a^n(t)$ transforms to $(1 - a x_0)^{-n}$ for `1 ≤ n`. -/
theorem laplaceBorelSeries_laplaceBorelKernel {X : Type*} (x₀ : X) [DecidableEq X]
    (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    laplaceBorelSeries x₀ (laplaceBorelKernel a n) = (resolvent a x₀) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact laplaceBorelSeries_laplaceBorelKernel_one x₀ a
  | succ m hm ih =>
    calc
      laplaceBorelSeries x₀ (laplaceBorelKernel a (m + 1))
        = (resolvent a x₀ * (1 - a • TauCeti.WordSeries.X x₀)) *
            laplaceBorelSeries x₀ (laplaceBorelKernel a (m + 1)) := by
        rw [resolvent_mul_one_sub, one_mul]
      _ = resolvent a x₀ *
            ((1 - a • TauCeti.WordSeries.X x₀) *
              laplaceBorelSeries x₀ (laplaceBorelKernel a (m + 1))) := by
        rw [mul_assoc]
      _ = resolvent a x₀ * laplaceBorelSeries x₀ (laplaceBorelKernel a m) := by
        rw [one_sub_smul_X_mul_laplaceBorelSeries_kernel x₀ a hm]
      _ = resolvent a x₀ * (resolvent a x₀) ^ m := by
        rw [ih]
      _ = (resolvent a x₀) ^ (m + 1) := by
        rw [← pow_succ']

private lemma hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t := by
  have h := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  convert h using 1
  · rfl
  · ring

private lemma hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  have h := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  convert h using 1
  · rfl
  · ring

private lemma deriv_cos_mul (ω : ℝ) :
    deriv (fun t : ℝ ↦ Real.cos (ω * t)) = fun t : ℝ ↦ -(ω * Real.sin (ω * t)) :=
  funext fun t ↦ (hasDerivAt_cos_mul ω t).deriv

private lemma iteratedDeriv_cos_mul_succ_succ (ω : ℝ) (k : ℕ) :
    iteratedDeriv (k + 2) (fun t : ℝ ↦ Real.cos (ω * t)) 0 =
      -(ω ^ 2) * iteratedDeriv k (fun t : ℝ ↦ Real.cos (ω * t)) 0 := by
  have hd2 :
      deriv (deriv (fun t : ℝ ↦ Real.cos (ω * t))) =
        fun t : ℝ ↦ -(ω ^ 2) * Real.cos (ω * t) := by
    rw [deriv_cos_mul]
    ext t
    have h := HasDerivAt.const_mul (-ω) (hasDerivAt_sin_mul ω t)
    have hfn :
        (fun s : ℝ ↦ (-ω) * Real.sin (ω * s)) =
          fun s : ℝ ↦ -(ω * Real.sin (ω * s)) := by
      ext s
      ring
    rw [hfn] at h
    rw [h.deriv]
    ring
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hd2, iteratedDeriv_const_mul_field]

private lemma one_add_sq_mul_laplaceBorelSeries_cos {X : Type*} (x₀ : X) [DecidableEq X] (ω : ℝ) :
    (1 + (ω ^ 2) • (TauCeti.WordSeries.X x₀) ^ 2) *
      laplaceBorelSeries x₀ (fun t : ℝ ↦ Real.cos (ω * t)) = 1 := by
  ext w
  rw [add_mul, one_mul, sq (TauCeti.WordSeries.X x₀), smul_mul_assoc, mul_assoc,
    TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_smul, smul_eq_mul, coeff_X_mul,
    TauCeti.WordSeries.coeff_one]
  cases hw : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.toListEquiv.injective hw
    subst hw1
    rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk]
    simp
  | cons y₁ rest₁ =>
    cases rest₁ with
    | nil =>
      have hwne : w ≠ 1 := by
        intro h
        have hl := congrArg FreeMonoid.toList h
        simp [hw] at hl
      simp only [hwne, ↓reduceIte]
      by_cases hy₁ : y₁ = x₀
      · subst hy₁
        have hwlen : w.toList.length = 1 := by simp [hw]
        rw [coeff_X_mul, laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk, hwlen]
        simp [iteratedDeriv_succ', deriv_cos_mul]
      · have hne_pow : w ≠ (FreeMonoid.of x₀) ^ w.toList.length := by
          intro h
          have hl := congrArg FreeMonoid.toList h
          rw [hw, toList_of_pow] at hl
          simp [hy₁] at hl
        rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk]
        simp [hy₁, hne_pow]
    | cons y₂ rest =>
      have hwne : w ≠ 1 := by
        intro h
        have hl := congrArg FreeMonoid.toList h
        simp [hw] at hl
      simp only [hwne, ↓reduceIte]
      have hweq : w = FreeMonoid.of y₁ * (FreeMonoid.of y₂ * FreeMonoid.ofList rest) := by
        apply FreeMonoid.toListEquiv.injective
        change w.toList = (FreeMonoid.of y₁ * (FreeMonoid.of y₂ * FreeMonoid.ofList rest)).toList
        simp [hw]
      by_cases hy₁ : y₁ = x₀
      · subst hy₁
        simp only [↓reduceIte]
        rw [coeff_X_mul, FreeMonoid.toList_ofList]
        by_cases hy₂ : y₂ = y₁
        · subst hy₂
          simp only [↓reduceIte]
          have hwlen : w.toList.length = rest.length + 2 := by simp [hw]
          have hrestlen : (FreeMonoid.ofList rest).toList.length = rest.length := by simp
          rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_mk,
            hwlen, hrestlen]
          have hcond :
              w = (FreeMonoid.of y₂) ^ (rest.length + 2) ↔
                FreeMonoid.ofList rest = (FreeMonoid.of y₂) ^ rest.length := by
            rw [hweq, pow_succ', pow_succ', mul_right_inj, mul_right_inj]
          by_cases hpow : FreeMonoid.ofList rest = (FreeMonoid.of y₂) ^ rest.length
          · have hpow' : w = (FreeMonoid.of y₂) ^ (rest.length + 2) := hcond.mpr hpow
            simp only [hpow, hpow', ↓reduceIte]
            rw [iteratedDeriv_cos_mul_succ_succ]
            ring
          · have hpow' : w ≠ (FreeMonoid.of y₂) ^ (rest.length + 2) := fun h ↦ hpow (hcond.mp h)
            simp [hpow, hpow']
        · simp only [hy₂, ↓reduceIte]
          have hne_pow : w ≠ (FreeMonoid.of y₁) ^ w.toList.length := by
            intro h
            have hl := congrArg FreeMonoid.toList h
            rw [hw, toList_of_pow, List.length_cons, List.length_cons, List.replicate_succ,
              List.replicate_succ, List.cons.injEq, List.cons.injEq] at hl
            exact hy₂ hl.2.1
          rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk]
          simp [hne_pow]
      · simp only [hy₁, ↓reduceIte]
        have hne_pow : w ≠ (FreeMonoid.of x₀) ^ w.toList.length := by
          intro h
          have hl := congrArg FreeMonoid.toList h
          rw [hw, toList_of_pow, List.length_cons, List.length_cons, List.replicate_succ,
            List.cons.injEq] at hl
          exact hy₁ hl.1
        rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk]
        simp [hne_pow]

/-- Table 1, Row 4 (line 768): $\cos(\omega t)$ transforms to $(1 + \omega^2 x_0^2)^{-1}$. -/
theorem laplaceBorelSeries_cos {X : Type*} (x₀ : X) [DecidableEq X] (ω : ℝ) :
    (1 + (ω ^ 2) • (TauCeti.WordSeries.X x₀) ^ 2) *
        laplaceBorelSeries x₀ (fun t : ℝ ↦ Real.cos (ω * t)) = 1 ∧
      laplaceBorelSeries x₀ (fun t : ℝ ↦ Real.cos (ω * t)) =
        TauCeti.WordSeries.invOneSub (-(ω ^ 2) • (TauCeti.WordSeries.X x₀) ^ 2) := by
  have h1 := one_add_sq_mul_laplaceBorelSeries_cos x₀ ω
  refine ⟨h1, ?_⟩
  let u : TauCeti.WordSeries X ℝ := -(ω ^ 2) • (TauCeti.WordSeries.X x₀) ^ 2
  have hu0 : TauCeti.WordSeries.constantCoeff u = 0 := by
    rw [TauCeti.WordSeries.constantCoeff_apply, TauCeti.WordSeries.coeff_smul,
      sq (TauCeti.WordSeries.X x₀), ← TauCeti.WordSeries.constantCoeff_apply, map_mul,
      TauCeti.WordSeries.constantCoeff_X, mul_zero, smul_zero]
  have h1sub : 1 - u = 1 + (ω ^ 2) • (TauCeti.WordSeries.X x₀) ^ 2 := by
    dsimp [u]
    rw [neg_smul, sub_neg_eq_add]
  calc
    laplaceBorelSeries x₀ (fun t : ℝ ↦ Real.cos (ω * t))
      = (TauCeti.WordSeries.invOneSub u * (1 - u)) *
          laplaceBorelSeries x₀ (fun t : ℝ ↦ Real.cos (ω * t)) := by
      rw [TauCeti.WordSeries.invOneSub_mul_one_sub hu0, one_mul]
    _ = TauCeti.WordSeries.invOneSub u *
          ((1 - u) * laplaceBorelSeries x₀ (fun t : ℝ ↦ Real.cos (ω * t))) := by
      rw [mul_assoc]
    _ = TauCeti.WordSeries.invOneSub u * 1 := by
      rw [h1sub, h1]
    _ = TauCeti.WordSeries.invOneSub u := mul_one _

/-- Counterexample to the printed Table 1, Row 3 formula (`imac_21_TG_1.tex:767` in
`arXiv:2209.05169v1`), where the binomial coefficient is printed as $\binom{i}{n-1}$ rather than
$\binom{n-1}{i}$ as in Eq. 47. For `n = 2` and `a = 1`, the printed function has constant-word
Laplace-Borel coefficient `0`, whereas `(resolvent 1 x₀) ^ 2` has constant-word coefficient `1`,
so their formal power series in `TauCeti.WordSeries X ℝ` are distinct. -/
theorem erratum_table1_row3_binom {X : Type*} (x₀ : X) [DecidableEq X] :
    let fPrinted : ℝ → ℝ := fun t ↦
      (∑ i ∈ Finset.range 2,
        (Nat.choose i (2 - 1) : ℝ) * ((1 : ℝ) ^ i * t ^ i / (i.factorial : ℝ))) *
        Real.exp (1 * t)
    TauCeti.WordSeries.coeff (1 : FreeMonoid X) (laplaceBorelSeries x₀ fPrinted) ≠
      TauCeti.WordSeries.coeff (1 : FreeMonoid X) ((resolvent (1 : ℝ) x₀) ^ 2) ∧
    laplaceBorelSeries x₀ fPrinted ≠ (resolvent (1 : ℝ) x₀) ^ 2 := by
  intro fPrinted
  have hlhs :
      TauCeti.WordSeries.coeff (1 : FreeMonoid X) (laplaceBorelSeries x₀ fPrinted) = 0 := by
    rw [laplaceBorelSeries_def, TauCeti.WordSeries.coeff_mk]
    simp [fPrinted, Finset.sum_range_succ]
  have hrhs :
      TauCeti.WordSeries.coeff (1 : FreeMonoid X) ((resolvent (1 : ℝ) x₀) ^ 2) = 1 := by
    rw [← TauCeti.WordSeries.constantCoeff_apply, map_pow, TauCeti.WordSeries.constantCoeff_apply,
      resolvent_coeff]
    simp
  have hne :
      TauCeti.WordSeries.coeff (1 : FreeMonoid X) (laplaceBorelSeries x₀ fPrinted) ≠
        TauCeti.WordSeries.coeff (1 : FreeMonoid X) ((resolvent (1 : ℝ) x₀) ^ 2) := by
    rw [hlhs, hrhs]
    exact zero_ne_one
  exact ⟨hne, fun h ↦ hne (congrArg (TauCeti.WordSeries.coeff (1 : FreeMonoid X)) h)⟩

end LaplaceBorelTable

/-! ### 3. Causal Iterated Volterra Integrals (Eq. 46 & Eqs. 48–50) -/

section CausalVolterra

/-- Vanishing at `t = 0` of any nonempty causal iterated Volterra product (Eq. 46). -/
theorem fliessVolterraProduct_zero (x : ℝ → ℝ) (a : ℝ) (α : ℕ) (rest : List (ℝ × ℕ)) :
    fliessVolterraProduct x ((a, α) :: rest) 0 = 0 := by
  rw [fliessVolterraProduct_cons, intervalIntegral.integral_same]

/-- Continuity of `fliessVolterraProduct x blocks` for continuous driving signal `x`. -/
theorem continuous_fliessVolterraProduct (x : ℝ → ℝ) (hx : Continuous x) :
    ∀ blocks : List (ℝ × ℕ), Continuous (fliessVolterraProduct x blocks)
  | [] => continuous_const
  | (a, α) :: rest => by
    have ih := continuous_fliessVolterraProduct x hx rest
    have hk := continuous_laplaceBorelKernel a α
    have heq :
        fliessVolterraProduct x ((a, α) :: rest) =
          fun t ↦ ∫ τ in (0 : ℝ)..t,
            laplaceBorelKernel a α (t - τ) * x τ * fliessVolterraProduct x rest τ :=
      funext fun t ↦ fliessVolterraProduct_cons x a α rest t
    rw [heq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((hk.comp (continuous_fst.sub continuous_snd)).mul (hx.comp continuous_snd)).mul
        (ih.comp continuous_snd))
      continuous_id

/-- Continuity of `fliessVolterraTail x aTail αTail blocks` for continuous driving signal `x`. -/
theorem continuous_fliessVolterraTail (x : ℝ → ℝ) (hx : Continuous x)
    (aTail : ℝ) (αTail : ℕ) :
    ∀ blocks : List (ℝ × ℕ), Continuous (fliessVolterraTail x aTail αTail blocks)
  | [] => by
    have heq : fliessVolterraTail x aTail αTail [] = laplaceBorelKernel aTail αTail :=
      funext fun t ↦ fliessVolterraTail_nil x aTail αTail t
    rw [heq]
    exact continuous_laplaceBorelKernel aTail αTail
  | (a, α) :: rest => by
    have ih := continuous_fliessVolterraTail x hx aTail αTail rest
    have hk := continuous_laplaceBorelKernel a α
    have heq :
        fliessVolterraTail x aTail αTail ((a, α) :: rest) =
          fun t ↦ ∫ τ in (0 : ℝ)..t,
            laplaceBorelKernel a α (t - τ) * x τ * fliessVolterraTail x aTail αTail rest τ :=
      funext fun t ↦ fliessVolterraTail_cons x aTail αTail a α rest t
    rw [heq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((hk.comp (continuous_fst.sub continuous_snd)).mul (hx.comp continuous_snd)).mul
        (ih.comp continuous_snd))
      continuous_id

/-- When the trailing kernel has `aTail = 0` and `αTail = 1`, `fliessVolterraTail` reduces
to `fliessVolterraProduct`. -/
theorem fliessVolterraTail_zero_param (x : ℝ → ℝ) :
    ∀ (blocks : List (ℝ × ℕ)) (t : ℝ),
      fliessVolterraTail x 0 1 blocks t = fliessVolterraProduct x blocks t
  | [], t => by
    rw [fliessVolterraTail_nil, fliessVolterraProduct_nil, laplaceBorelKernel_one, zero_mul,
      Real.exp_zero]
  | (a, α) :: rest, t => by
    rw [fliessVolterraTail_cons, fliessVolterraProduct_cons]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [fliessVolterraTail_zero_param x rest τ]

/-- A single-block causal iterated Volterra product equals the first-order linear Volterra
convolution operator `volterraConvLinear (laplaceBorelKernel a α) x t` (Eq. 49). -/
theorem fliessVolterraProduct_singleton_eq_volterraConvLinear (a : ℝ) (α : ℕ) (x : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    fliessVolterraProduct x [(a, α)] t =
      volterraConvLinear (laplaceBorelKernel a α) x t := by
  rw [fliessVolterraProduct_cons, volterraConvLinear_apply]
  have hmul :
      (∫ τ in (0 : ℝ)..t,
        laplaceBorelKernel a α (t - τ) * x τ * fliessVolterraProduct x [] τ) =
      ∫ τ in (0 : ℝ)..t, laplaceBorelKernel a α (t - τ) * x (t - (t - τ)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [fliessVolterraProduct_nil, mul_one, sub_sub_cancel]
  rw [hmul, intervalIntegral.integral_comp_sub_left
    (fun s ↦ laplaceBorelKernel a α s * x (t - s)) t, sub_self, sub_zero,
    intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]

end CausalVolterra

end Papers.arxiv_2209_05169
