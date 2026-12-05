module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Treanungkur Mal, "On Some Applications to
   the Newton--Raphson Method", arXiv:2211.07433 (v2), https://arxiv.org/abs/2211.07433.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2211_07433.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadrature Definitions, Peano Kernel Representation, and Decay Bounds (`arXiv:2211.07433v2`)

Defines the Newton-generated composite trapezoidal quadrature sum $Q_N$, local errors $E_n$,
remainders $R_N$, limiting error $E_\infty$, and uniform trapezoidal error $E_{\mathrm{unif}}$,
develops the interior-$C^2$ Peano-kernel error representation and uniform one-panel lower bound
$E_{\mathrm{unif}} \ge \frac{m}{12}(b - a)^3$, and proves quantitative geometric/cubic decay
estimates for quadratically contracting positive sequences, under standard Lean axioms.

## Main definitions and results

- `Papers.«arxiv-2211.07433».newtonTrapezoid`, `Papers.«arxiv-2211.07433».newtonQuadrature`,
  `Papers.«arxiv-2211.07433».newtonLocalError`, `Papers.«arxiv-2211.07433».newtonRemainder`,
  `Papers.«arxiv-2211.07433».newtonLimitingError`,
  `Papers.«arxiv-2211.07433».uniformTrapezoidalError`.
- `Papers.«arxiv-2211.07433».trapezoidalRule_sub_integral_eq_peano_of_Ioo`: Peano-kernel
  remainder identity on `[u, v]` requiring derivatives only on the open interior `(u, v)`.
- `Papers.«arxiv-2211.07433».trapezoidalRule_sub_integral_eq_peano_of_contDiffOn`: specialization
  to subintervals `[u, v] ⊆ [a, b]` of a $C^2([a, b])$ function.
- `Papers.«arxiv-2211.07433».peano_panel_error_bounds_of_contDiffOn`: sharp two-sided panel
  estimate `(m / 12) * (v - u)^3 ≤ T(f; u, v) - ∫_u^v f ≤ (M / 12) * (v - u)^3`.
- `Papers.«arxiv-2211.07433».uniformTrapezoidalError_eq_peano`,
  `Papers.«arxiv-2211.07433».uniformTrapezoidalError_ge`: Peano-kernel representation and lower
  bound for `uniformTrapezoidalError f a b` on `C2NewtonClass`.
- `Papers.«arxiv-2211.07433».pow_sub_one_le_of_quad_le`,
  `Papers.«arxiv-2211.07433».geom_pow_le_of_lt_one`,
  `Papers.«arxiv-2211.07433».summable_cube_and_tsum_le_of_small_init`,
  `Papers.«arxiv-2211.07433».exists_tail_cube_sum_le_of_tendsto_zero`: sequence bounds for the
  limiting error analysis in Sections 4–5.

## References

- Treanungkur Mal, *On Some Applications to the Newton--Raphson Method*, `arXiv:2211.07433v2`
  (`newton.tex`, Sections 3–5 and line 753).
-/

public section

namespace Papers.arxiv_2211_07433

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-! ### 1. Quadrature Definitions -/

section QuadratureDefs

/-- Local trapezoidal approximation `T_n = (h_n / 2) * (f(x_n) + f(x_{n+1}))` on `[x_{n+1}, x_n]`
(Section 3, `newton.tex` lines 263–266). -/
noncomputable def newtonTrapezoid (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (newtonDecrement f a b n / 2) * (f (newtonIter f a b n) + f (newtonIter f a b (n + 1)))

theorem newtonTrapezoid_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonTrapezoid f a b n =
      (newtonDecrement f a b n / 2) * (f (newtonIter f a b n) + f (newtonIter f a b (n + 1))) := by
  rw [newtonTrapezoid]

/-- `T_n` coincides with `intervalIntegral.trapezoidalRule f x_{n+1} x_n`. -/
theorem newtonTrapezoid_eq_trapezoidalRule (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonTrapezoid f a b n =
      trapezoidalRule f (newtonIter f a b (n + 1)) (newtonIter f a b n) := by
  rw [newtonTrapezoid_def, newtonDecrement_def, trapezoidalRule_def]
  ring

/-- The `N`-panel Newton-generated composite trapezoidal sum `Q_N = ∑_{n=0}^{N-1} T_n`
(Section 3, `newton.tex` line 270). -/
noncomputable def newtonQuadrature (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, newtonTrapezoid f a b n

theorem newtonQuadrature_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    newtonQuadrature f a b N = ∑ n ∈ Finset.range N, newtonTrapezoid f a b n := by
  rw [newtonQuadrature]

@[simp]
theorem newtonQuadrature_zero (f : ℝ → ℝ) (a b : ℝ) :
    newtonQuadrature f a b 0 = 0 := by
  simp [newtonQuadrature_def]

@[simp]
theorem newtonQuadrature_succ (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    newtonQuadrature f a b (N + 1) = newtonQuadrature f a b N + newtonTrapezoid f a b N := by
  rw [newtonQuadrature_def, Finset.sum_range_succ, ← newtonQuadrature_def]

/-- Local quadrature error `E_n = T_n - ∫_{x_{n+1}}^{x_n} f(x) dx` (Proposition 3.1,
`newton.tex` lines 291–293). -/
noncomputable def newtonLocalError (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  newtonTrapezoid f a b n - ∫ x in newtonIter f a b (n + 1)..newtonIter f a b n, f x

theorem newtonLocalError_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonLocalError f a b n =
      newtonTrapezoid f a b n - ∫ x in newtonIter f a b (n + 1)..newtonIter f a b n, f x := by
  rw [newtonLocalError]

/-- Tail remainder `R_N = ∫_a^{x_N} f(x) dx` (Proposition 3.1, `newton.tex` line 295). -/
noncomputable def newtonRemainder (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ∫ x in a..newtonIter f a b N, f x

theorem newtonRemainder_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    newtonRemainder f a b N = ∫ x in a..newtonIter f a b N, f x := by
  rw [newtonRemainder]

@[simp]
theorem newtonRemainder_zero (f : ℝ → ℝ) (a b : ℝ) :
    newtonRemainder f a b 0 = ∫ x in a..b, f x := by
  simp [newtonRemainder_def]

/-- Limiting error `E_∞ = ∑_{n=0}^{∞} E_n` (Section 4–5, `newton.tex` lines 491, 688). -/
noncomputable def newtonLimitingError (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑' n : ℕ, newtonLocalError f a b n

theorem newtonLimitingError_def (f : ℝ → ℝ) (a b : ℝ) :
    newtonLimitingError f a b = ∑' n : ℕ, newtonLocalError f a b n := by
  rw [newtonLimitingError]

/-- Error of the one-panel trapezoidal rule on `[a, b]`: `E_unif = T[f] - ∫_a^b f(x) dx`
(Section 5, `newton.tex` lines 747–749). -/
noncomputable def uniformTrapezoidalError (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  trapezoidalRule f a b - ∫ x in a..b, f x

theorem uniformTrapezoidalError_def (f : ℝ → ℝ) (a b : ℝ) :
    uniformTrapezoidalError f a b = trapezoidalRule f a b - ∫ x in a..b, f x := by
  rw [uniformTrapezoidalError]

end QuadratureDefs

/-! ### 2. Interior-$C^2$ Peano Kernel Representation and Panel Bounds -/

section PeanoKernel

/-- Evaluation of the positive quadratic Peano kernel integral
`∫ x in u..v, (x - u) * (v - x) = (v - u) ^ 3 / 6`. -/
private lemma integral_peano_kernel_pos (u v : ℝ) :
    ∫ x in u..v, (x - u) * (v - x) = (v - u) ^ 3 / 6 := by
  have hderiv : ∀ x ∈ [[u, v]],
      HasDerivAt (fun t : ℝ ↦ -(t * t * t) / 3 + (u + v) / 2 * (t * t) - u * v * t)
        ((x - u) * (v - x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t * t * t) / 3) (-(x ^ 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (x + x) x := by
        convert (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x) using 1
        ring
      have hcube : HasDerivAt (fun t : ℝ ↦ t * t * t) ((x + x) * x + x * x * 1) x :=
        hsq.fun_mul (hasDerivAt_id' x)
      convert (hcube.fun_neg).div_const 3 using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (u + v) / 2 * (t * t)) ((u + v) * x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (x + x) x := by
        convert (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x) using 1
        ring
      convert hsq.const_mul ((u + v) / 2) using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ u * v * t) (u * v) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (u * v)
    convert (h1.add h2).sub h3 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x - u) * (v - x)) volume u v :=
    ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).intervalIntegrable u v
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Interior-$C^2$ Peano-kernel representation** of the single-panel trapezoidal error:
when `u ≤ v`, `f` and `f'` are continuous on `[u, v]` and differentiable on `(u, v)` with
`HasDerivAt f (f' x) x` and `HasDerivAt f' (f'' x) x` for `x ∈ Ioo u v`, and `f''` is interval
integrable on `u..v`, we have
`trapezoidalRule f u v - ∫ x in u..v, f x = (1 / 2) * ∫ x in u..v, (x - u) * (v - x) * f'' x`. -/
theorem trapezoidalRule_sub_integral_eq_peano_of_Ioo {f f' f'' : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hf_cont : ContinuousOn f (Icc u v))
    (hf'_cont : ContinuousOn f' (Icc u v))
    (hf : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume u v) :
    trapezoidalRule f u v - ∫ x in u..v, f x =
      (1 / 2) * ∫ x in u..v, (x - u) * (v - x) * f'' x := by
  let K : ℝ → ℝ := fun x ↦ (1 / 2) * (x - u) * (v - x)
  let K' : ℝ → ℝ := fun x ↦ (u + v) / 2 - x
  let G : ℝ → ℝ := fun x ↦ K x * f' x - K' x * f x
  let g : ℝ → ℝ := fun x ↦ K x * f'' x + f x
  have hK_cont : Continuous K :=
    (continuous_const.mul (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id)
  have hK'_cont : Continuous K' := continuous_const.sub continuous_id
  have hG_cont : ContinuousOn G (Icc u v) :=
    (hK_cont.continuousOn.mul hf'_cont).sub (hK'_cont.continuousOn.mul hf_cont)
  have hG_deriv : ∀ x ∈ Ioo u v, HasDerivAt G (g x) x := by
    intro x hx
    have hK : HasDerivAt K (K' x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - u)) (1 / 2) x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).sub_const u).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ v - t) (-1) x := by
        simpa only [zero_sub] using (hasDerivAt_const x v).fun_sub (hasDerivAt_id' x)
      convert h1.fun_mul h2 using 1
      dsimp only [K']
      ring
    have hK' : HasDerivAt K' (-1) x := by
      simpa only [zero_sub] using (hasDerivAt_const x ((u + v) / 2)).fun_sub (hasDerivAt_id' x)
    convert (hK.fun_mul (hf' x hx)).fun_sub (hK'.fun_mul (hf x hx)) using 1
    dsimp only [g]
    ring
  have hK_int : IntervalIntegrable (fun x ↦ K x * f'' x) volume u v :=
    hf''.continuousOn_mul hK_cont.continuousOn
  have hf_int : IntervalIntegrable f volume u v := hf_cont.intervalIntegrable_of_Icc huv
  have hg_int : IntervalIntegrable g volume u v := hK_int.add hf_int
  have hftc : ∫ x in u..v, g x = G v - G u :=
    integral_eq_sub_of_hasDerivAt_of_le huv hG_cont hG_deriv hg_int
  have hsum : ∫ x in u..v, g x = (∫ x in u..v, K x * f'' x) + ∫ x in u..v, f x :=
    integral_add hK_int hf_int
  have hpull : ∫ x in u..v, K x * f'' x =
      (1 / 2) * ∫ x in u..v, (x - u) * (v - x) * f'' x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with x
    dsimp only [K]
    ring
  have hG_sub : G v - G u = trapezoidalRule f u v := by
    rw [trapezoidalRule_def]
    dsimp only [G, K, K']
    ring
  linarith

/-- **Peano-kernel representation for $C^2([a, b])$ functions** on any subinterval
`[u, v] ⊆ [a, b]` with `u ≤ v`. -/
theorem trapezoidalRule_sub_integral_eq_peano_of_contDiffOn {f : ℝ → ℝ} {a b u v : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    trapezoidalRule f u v - ∫ x in u..v, f x =
      (1 / 2) * ∫ x in u..v, (x - u) * (v - x) * iteratedDerivWithin 2 f (Icc a b) x := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hf_cont : ContinuousOn f (Icc u v) := hf.continuousOn.mono hsub
  have hf'_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc u v) :=
    (hf.continuousOn_derivWithin huniq (by norm_num)).mono hsub
  have hf''_cont : ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc u v) :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) huniq).mono hsub
  have hf''_int : IntervalIntegrable (iteratedDerivWithin 2 f (Icc a b)) volume u v :=
    hf''_cont.intervalIntegrable_of_Icc huv
  have hf_diff : DifferentiableOn ℝ f (Icc a b) := hf.differentiableOn (by norm_num)
  have hf'_diff : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Icc a b)) (Icc a b) :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num) huniq
  have hf_deriv : ∀ x ∈ Ioo u v, HasDerivAt f (derivWithin f (Icc a b) x) x := by
    intro x hx
    have hx_ab : x ∈ Ioo a b := ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩
    exact (hf_diff x (Ioo_subset_Icc_self hx_ab)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx_ab.1 hx_ab.2)
  have hf'_deriv : ∀ x ∈ Ioo u v,
      HasDerivAt (derivWithin f (Icc a b)) (iteratedDerivWithin 2 f (Icc a b) x) x := by
    intro x hx
    have hx_ab : x ∈ Ioo a b := ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩
    have hd := (hf'_diff x (Ioo_subset_Icc_self hx_ab)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx_ab.1 hx_ab.2)
    rw [← iteratedDerivWithin_succ, iteratedDerivWithin_one] at hd
    exact hd
  exact trapezoidalRule_sub_integral_eq_peano_of_Ioo
    huv hf_cont hf'_cont hf_deriv hf'_deriv hf''_int

/-- **Two-sided Peano-kernel error estimate** for a $C^2([a, b])$ function whose second
derivative satisfies `m ≤ iteratedDerivWithin 2 f (Icc a b) x ≤ M` on `[a, b]`. -/
theorem peano_panel_error_bounds_of_contDiffOn {f : ℝ → ℝ} {a b m M u v : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hf2 : ∀ x ∈ Icc a b, iteratedDerivWithin 2 f (Icc a b) x ∈ Icc m M)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    (m / 12) * (v - u) ^ 3 ≤ trapezoidalRule f u v - ∫ x in u..v, f x ∧
      trapezoidalRule f u v - ∫ x in u..v, f x ≤ (M / 12) * (v - u) ^ 3 := by
  rw [trapezoidalRule_sub_integral_eq_peano_of_contDiffOn hab hf hu hv huv]
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hker_cont : Continuous (fun x : ℝ ↦ (x - u) * (v - x)) :=
    (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
  have hf''_cont : ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc u v) :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) huniq).mono hsub
  have hint_f'' : IntervalIntegrable
      (fun x ↦ (x - u) * (v - x) * iteratedDerivWithin 2 f (Icc a b) x) volume u v :=
    (hf''_cont.intervalIntegrable_of_Icc huv).continuousOn_mul hker_cont.continuousOn
  have hint_m : IntervalIntegrable (fun x ↦ (x - u) * (v - x) * m) volume u v :=
    (hker_cont.mul continuous_const).intervalIntegrable u v
  have hint_M : IntervalIntegrable (fun x ↦ (x - u) * (v - x) * M) volume u v :=
    (hker_cont.mul continuous_const).intervalIntegrable u v
  have hmono_lo : ∫ x in u..v, (x - u) * (v - x) * m ≤
      ∫ x in u..v, (x - u) * (v - x) * iteratedDerivWithin 2 f (Icc a b) x := by
    refine integral_mono_on huv hint_m hint_f'' fun x hx ↦ ?_
    have hker_nonneg : 0 ≤ (x - u) * (v - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    exact mul_le_mul_of_nonneg_left (hf2 x (hsub hx)).1 hker_nonneg
  have hmono_hi :
      ∫ x in u..v, (x - u) * (v - x) * iteratedDerivWithin 2 f (Icc a b) x ≤
        ∫ x in u..v, (x - u) * (v - x) * M := by
    refine integral_mono_on huv hint_f'' hint_M fun x hx ↦ ?_
    have hker_nonneg : 0 ≤ (x - u) * (v - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    exact mul_le_mul_of_nonneg_left (hf2 x (hsub hx)).2 hker_nonneg
  rw [intervalIntegral.integral_mul_const, integral_peano_kernel_pos] at hmono_lo hmono_hi
  refine ⟨?_, ?_⟩
  · calc
      (m / 12) * (v - u) ^ 3 = (1 / 2) * ((v - u) ^ 3 / 6 * m) := by ring
      _ ≤ (1 / 2) * ∫ x in u..v, (x - u) * (v - x) * iteratedDerivWithin 2 f (Icc a b) x :=
        mul_le_mul_of_nonneg_left hmono_lo (by norm_num)
  · calc
      (1 / 2) * ∫ x in u..v, (x - u) * (v - x) * iteratedDerivWithin 2 f (Icc a b) x
          ≤ (1 / 2) * ((v - u) ^ 3 / 6 * M) :=
        mul_le_mul_of_nonneg_left hmono_hi (by norm_num)
      _ = (M / 12) * (v - u) ^ 3 := by ring

/-- Peano-kernel representation of the uniform one-panel trapezoidal error `E_unif` on `[a, b]`
for `f ∈ C2NewtonClass f a b m M`. -/
theorem uniformTrapezoidalError_eq_peano {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) :
    uniformTrapezoidalError f a b =
      (1 / 2) * ∫ x in a..b, (x - a) * (b - x) * iteratedDerivWithin 2 f (Icc a b) x := by
  rw [uniformTrapezoidalError_def]
  exact trapezoidalRule_sub_integral_eq_peano_of_contDiffOn hf.hab hf.contDiff
    (left_mem_Icc.mpr hf.hab.le) (right_mem_Icc.mpr hf.hab.le) hf.hab.le

/-- Uniform one-panel trapezoidal error lower bound `E_unif ≥ (m / 12) * (b - a) ^ 3`
(`newton.tex` line 753). -/
theorem uniformTrapezoidalError_ge {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) :
    (m / 12) * (b - a) ^ 3 ≤ uniformTrapezoidalError f a b := by
  rw [uniformTrapezoidalError_def]
  exact (peano_panel_error_bounds_of_contDiffOn hf.hab hf.contDiff hf.second_deriv_mem
    (left_mem_Icc.mpr hf.hab.le) (right_mem_Icc.mpr hf.hab.le) hf.hab.le).1

end PeanoKernel

/-! ### 2. Quantitative Geometric and Cubic Decay Bounds for Sections 4–5 -/

section SequenceDecay

/-- Quadratic contraction `h (n + 1) ≤ A * h n ^ 2` for a nonnegative sequence yields the
super-exponential bound `h n ≤ h 0 * (A * h 0) ^ (2 ^ n - 1)`. -/
theorem pow_sub_one_le_of_quad_le {h : ℕ → ℝ} {A : ℝ}
    (h0 : ∀ n, 0 ≤ h n) (hA : 0 ≤ A) (hquad : ∀ n, h (n + 1) ≤ A * h n ^ 2) :
    ∀ n, h n ≤ h 0 * (A * h 0) ^ (2 ^ n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hexp : 2 ^ (n + 1) - 1 = (2 ^ n - 1) * 2 + 1 := by
      rw [pow_succ]
      omega
    calc
      h (n + 1) ≤ A * h n ^ 2 := hquad n
      _ ≤ A * (h 0 * (A * h 0) ^ (2 ^ n - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 n) ih 2) hA
      _ = h 0 * (A * h 0) ^ (2 ^ (n + 1) - 1) := by
        rw [hexp, pow_add, pow_one, pow_mul]
        ring

/-- For `0 ≤ q < 1`, `q ^ (2 ^ n - 1) ≤ q ^ n` for all `n : ℕ`. -/
theorem geom_pow_le_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ n, q ^ (2 ^ n - 1) ≤ q ^ n := by
  intro n
  exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_sub_one_of_lt Nat.lt_two_pow_self)

/-- If `h ≥ 0` satisfies `h (n + 1) ≤ A * h n ^ 2` with `A ≥ 0` and `A * h 0 < 1`, then
`h n ^ 3` is summable and `∑' n, h n ^ 3 ≤ h 0 ^ 3 / (1 - (A * h 0) ^ 3)`. -/
theorem summable_cube_and_tsum_le_of_small_init {h : ℕ → ℝ} {A : ℝ}
    (h0 : ∀ n, 0 ≤ h n) (hA : 0 ≤ A) (hquad : ∀ n, h (n + 1) ≤ A * h n ^ 2)
    (hq : A * h 0 < 1) :
    Summable (fun n ↦ h n ^ 3) ∧
      ∑' n : ℕ, h n ^ 3 ≤ h 0 ^ 3 / (1 - (A * h 0) ^ 3) := by
  set q : ℝ := A * h 0
  have hq0 : 0 ≤ q := mul_nonneg hA (h0 0)
  have hq3_0 : 0 ≤ q ^ 3 := pow_nonneg hq0 3
  have hq3_1 : q ^ 3 < 1 := pow_lt_one₀ hq0 hq (by norm_num)
  have h_le : ∀ n : ℕ, h n ^ 3 ≤ h 0 ^ 3 * (q ^ 3) ^ n := by
    intro n
    have hn1 : h n ≤ h 0 * q ^ (2 ^ n - 1) := pow_sub_one_le_of_quad_le h0 hA hquad n
    have hn2 : h 0 * q ^ (2 ^ n - 1) ≤ h 0 * q ^ n :=
      mul_le_mul_of_nonneg_left (geom_pow_le_of_lt_one hq0 hq n) (h0 0)
    have hn : h n ≤ h 0 * q ^ n := hn1.trans hn2
    calc
      h n ^ 3 ≤ (h 0 * q ^ n) ^ 3 := pow_le_pow_left₀ (h0 n) hn 3
      _ = h 0 ^ 3 * (q ^ 3) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
  have hgeom : Summable (fun n : ℕ ↦ h 0 ^ 3 * (q ^ 3) ^ n) :=
    (summable_geometric_of_lt_one hq3_0 hq3_1).mul_left (h 0 ^ 3)
  have hsumm : Summable (fun n ↦ h n ^ 3) :=
    .of_nonneg_of_le (fun n ↦ pow_nonneg (h0 n) 3) h_le hgeom
  refine ⟨hsumm, ?_⟩
  calc
    ∑' n : ℕ, h n ^ 3 ≤ ∑' n : ℕ, h 0 ^ 3 * (q ^ 3) ^ n := hsumm.tsum_le_tsum h_le hgeom
    _ = h 0 ^ 3 * ∑' n : ℕ, (q ^ 3) ^ n := tsum_mul_left
    _ = h 0 ^ 3 * (1 - q ^ 3)⁻¹ := by rw [tsum_geometric_of_lt_one hq3_0 hq3_1]
    _ = h 0 ^ 3 / (1 - q ^ 3) := (div_eq_mul_inv _ _).symm

/-- If `h ≥ 0` satisfies `h (n + 1) ≤ A * h n ^ 2` with `A ≥ 0` and `h n → 0`, then
`h n ^ 3` is summable and for all sufficiently large `N`,
`∑' k, h (N + k) ^ 3 ≤ (8 / 7 : ℝ) * h N ^ 3`. -/
theorem exists_tail_cube_sum_le_of_tendsto_zero {h : ℕ → ℝ} {A : ℝ}
    (h0 : ∀ n, 0 ≤ h n) (hA : 0 ≤ A) (hquad : ∀ n, h (n + 1) ≤ A * h n ^ 2)
    (htend : Tendsto h atTop (𝓝 0)) :
    Summable (fun n ↦ h n ^ 3) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∑' k : ℕ, h (N + k) ^ 3 ≤ (8 / 7 : ℝ) * h N ^ 3 := by
  have hmul_tend : Tendsto (fun n ↦ A * h n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htend
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hmul_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have htail : ∀ N ≥ N₀, Summable (fun k ↦ h (N + k) ^ 3) ∧
      ∑' k : ℕ, h (N + k) ^ 3 ≤ (8 / 7 : ℝ) * h N ^ 3 := by
    intro N hN
    have hAN_lt : A * h N < 1 / 2 := hN₀ N hN
    have hAN_one : A * h N < 1 := hAN_lt.trans (by norm_num)
    have hshift := summable_cube_and_tsum_le_of_small_init (fun k ↦ h0 (N + k)) hA
      (fun k ↦ by simpa only [Nat.add_assoc] using hquad (N + k)) hAN_one
    rw [Nat.add_zero] at hshift
    refine ⟨hshift.1, ?_⟩
    have hAN_nonneg : 0 ≤ A * h N := mul_nonneg hA (h0 N)
    have hcube_le : (A * h N) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hAN_nonneg hAN_lt.le 3
    have hden_pos : (0 : ℝ) < 7 / 8 := by norm_num
    have hden_le : (7 / 8 : ℝ) ≤ 1 - (A * h N) ^ 3 := by linarith
    calc
      ∑' k : ℕ, h (N + k) ^ 3 ≤ h N ^ 3 / (1 - (A * h N) ^ 3) := hshift.2
      _ ≤ h N ^ 3 / (7 / 8) :=
        div_le_div_of_nonneg_left (pow_nonneg (h0 N) 3) hden_pos hden_le
      _ = (8 / 7 : ℝ) * h N ^ 3 := by ring
  have hsumm : Summable (fun n ↦ h n ^ 3) := by
    refine (summable_nat_add_iff N₀).mp ?_
    simpa only [add_comm _ N₀] using (htail N₀ le_rfl).1
  exact ⟨hsumm, N₀, fun N hN ↦ (htail N hN).2⟩

end SequenceDecay

end Papers.arxiv_2211_07433
