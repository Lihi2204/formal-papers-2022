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

public import Papers.arxiv_2211_07433.NewtonPartition
public import Papers.arxiv_2211_07433.PeanoTrapezoid

/-!
# Newton Quadrature and Local Error (`arXiv:2211.07433v2`)

Formalizes Section 3 (`newton.tex`, lines 260–396) of Treanungkur Mal, *On Some Applications to
the Newton--Raphson Method* (`arXiv:2211.07433v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Newton trapezoidal quadrature** (`newtonTrapezoid`, `newtonQuadrature`): algebraic division
   form `T_n = (1 / 2) * (f(x_n) / f'(x_n)) * (f(x_n) + f(x_{n+1}))`, positivity on
   `C2NewtonClass`, composite trapezoidal sum representation, strict monotonicity in `N`, and
   telescoping of panel integrals `∑_{n=0}^{N-1} ∫_{x_{n+1}}^{x_n} f = ∫_{x_N}^b f`.
2. **Exact quadrature decomposition** (`\label{prop: 3.1}`, `exact_quadrature_decomposition`):
   for every `N : ℕ`,
   $$\int_a^b f(x)\,dx = Q_N - \sum_{n=0}^{N-1} E_n + R_N.$$
3. **Peano-kernel representation** (Proposition 3.2, `newtonLocalError_eq_peano`):
   $$E_n = \frac{1}{2} \int_{x_{n+1}}^{x_n} (x - x_{n+1})(x_n - x) f''(x)\,dx.$$
4. **Local error bounds and convexity overestimation** (`\label{cor: 3.3}`,
   `newtonLocalError_bounds`, `newtonLocalError_pos`, `integral_lt_newtonTrapezoid`):
   $\frac{m}{12} h_n^3 \le E_n \le \frac{M}{12} h_n^3$, strict positivity $E_n > 0$, and
   overestimation $\int_{x_{n+1}}^{x_n} f(x)\,dx < T_n$ on every Newton interval.

## Main results

- `Papers.«arxiv-2211.07433».newtonTrapezoid_eq_div`,
  `Papers.«arxiv-2211.07433».newtonTrapezoid_pos`,
  `Papers.«arxiv-2211.07433».newtonQuadrature_eq_sum_trapezoidalRule`,
  `Papers.«arxiv-2211.07433».newtonQuadrature_nonneg`,
  `Papers.«arxiv-2211.07433».newtonQuadrature_pos`,
  `Papers.«arxiv-2211.07433».newtonQuadrature_lt_succ`,
  `Papers.«arxiv-2211.07433».newtonQuadrature_strictMono`,
  `Papers.«arxiv-2211.07433».sum_integral_newtonIter`,
  `Papers.«arxiv-2211.07433».newtonRemainder_pos`
- `Papers.«arxiv-2211.07433».integral_eq_newtonRemainder_add_tail`,
  `Papers.«arxiv-2211.07433».integral_newtonIter_eq_sub_localError`,
  `Papers.«arxiv-2211.07433».exact_quadrature_decomposition`,
  `Papers.«arxiv-2211.07433».newtonQuadrature_sub_integral_eq`
- `Papers.«arxiv-2211.07433».trapezoidalRule_sub_integral_affine`,
  `Papers.«arxiv-2211.07433».newtonLocalError_eq_peano`
- `Papers.«arxiv-2211.07433».newtonLocalError_bounds`,
  `Papers.«arxiv-2211.07433».newtonLocalError_pos`,
  `Papers.«arxiv-2211.07433».abs_newtonLocalError_le`,
  `Papers.«arxiv-2211.07433».integral_lt_newtonTrapezoid`,
  `Papers.«arxiv-2211.07433».integral_tail_lt_newtonQuadrature`

## References

- Treanungkur Mal, *On Some Applications to the Newton--Raphson Method*, `arXiv:2211.07433v2`,
  Section 3 (`newton.tex`, lines 260–396).
-/

public section

namespace Papers.arxiv_2211_07433

open MeasureTheory Set intervalIntegral
open scoped Interval

/-! ### 1. Newton Trapezoidal Quadrature Identities -/

section QuadratureIdentities

/-- Expresses the local Newton trapezoidal panel `newtonTrapezoid f a b n` directly in terms of
`f (x_n) / derivWithin f (Icc a b) (x_n)` and the endpoint sum `f (x_n) + f (x_{n+1})`. -/
theorem newtonTrapezoid_eq_div (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonTrapezoid f a b n =
      (1 / 2) * (f (newtonIter f a b n) / derivWithin f (Icc a b) (newtonIter f a b n)) *
        (f (newtonIter f a b n) + f (newtonIter f a b (n + 1))) := by
  rw [newtonTrapezoid_def, newtonDecrement_eq_div]
  ring

/-- Each local Newton trapezoidal approximation `T_n` is strictly positive for `C2NewtonClass`. -/
theorem newtonTrapezoid_pos {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (n : ℕ) :
    0 < newtonTrapezoid f a b n := by
  rw [newtonTrapezoid_def]
  have hdec : 0 < newtonDecrement f a b n := newtonDecrement_pos hf n
  have hfn : 0 < f (newtonIter f a b n) := hf.pos_of_mem_Ioc (newtonIter_mem_Ioc hf n)
  have hfnp1 : 0 < f (newtonIter f a b (n + 1)) :=
    hf.pos_of_mem_Ioc (newtonIter_mem_Ioc hf (n + 1))
  positivity

/-- Expresses the `N`-panel Newton quadrature `newtonQuadrature f a b N` as the sum of
single-panel trapezoidal rules over the Newton intervals `[x_{n+1}, x_n]`. -/
theorem newtonQuadrature_eq_sum_trapezoidalRule (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    newtonQuadrature f a b N =
      ∑ n ∈ Finset.range N, trapezoidalRule f (newtonIter f a b (n + 1)) (newtonIter f a b n) := by
  rw [newtonQuadrature_def]
  simp_rw [newtonTrapezoid_eq_trapezoidalRule]

/-- Every Newton quadrature sum `Q_N` is nonnegative for `C2NewtonClass`. -/
theorem newtonQuadrature_nonneg {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    0 ≤ newtonQuadrature f a b N := by
  rw [newtonQuadrature_def]
  exact Finset.sum_nonneg fun n _ ↦ (newtonTrapezoid_pos hf n).le

/-- Every nonempty Newton quadrature sum `Q_N` (`0 < N`) is strictly positive for
`C2NewtonClass`. -/
theorem newtonQuadrature_pos {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) {N : ℕ} (hN : 0 < N) :
    0 < newtonQuadrature f a b N := by
  rw [newtonQuadrature_def]
  exact Finset.sum_pos (fun n _ ↦ newtonTrapezoid_pos hf n) ⟨0, Finset.mem_range.mpr hN⟩

/-- Adding another Newton panel strictly increases the composite trapezoidal sum `Q_N`. -/
theorem newtonQuadrature_lt_succ {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    newtonQuadrature f a b N < newtonQuadrature f a b (N + 1) := by
  rw [newtonQuadrature_succ]
  linarith [newtonTrapezoid_pos hf N]

/-- The sequence of Newton quadrature approximations `N ↦ Q_N` is strictly increasing. -/
theorem newtonQuadrature_strictMono {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) :
    StrictMono (newtonQuadrature f a b) :=
  strictMono_nat_of_lt_succ (newtonQuadrature_lt_succ hf)

private lemma intervalIntegrable_of_mem_Icc {f : ℝ → ℝ} {a b m M u v : ℝ}
    (hf : C2NewtonClass f a b m M) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    IntervalIntegrable f volume u v := by
  have hint : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable_of_Icc hf.hab.le
  rw [← uIcc_of_le hf.hab.le] at hu hv
  exact hint.mono_set (uIcc_subset_Icc hu hv)

/-- Telescoping identity for integrals over the first `N` Newton intervals `[x_{n+1}, x_n]`. -/
theorem sum_integral_newtonIter {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∫ x in newtonIter f a b (n + 1)..newtonIter f a b n, f x) =
      ∫ x in newtonIter f a b N..b, f x := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    refine integral_add_adjacent_intervals ?_ ?_
    · exact intervalIntegrable_of_mem_Icc hf (newtonIter_mem_Icc hf (N + 1))
        (newtonIter_mem_Icc hf N)
    · exact intervalIntegrable_of_mem_Icc hf (newtonIter_mem_Icc hf N) (right_mem_Icc.mpr hf.hab.le)

/-- The tail remainder integral `R_N = ∫_a^{x_N} f(x) dx` is strictly positive. -/
theorem newtonRemainder_pos {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    0 < newtonRemainder f a b N := by
  have hxN : newtonIter f a b N ∈ Ioc a b := newtonIter_mem_Ioc hf N
  have hint : IntervalIntegrable f volume a (newtonIter f a b N) :=
    intervalIntegrable_of_mem_Icc hf (left_mem_Icc.mpr hf.hab.le) (Ioc_subset_Icc_self hxN)
  rw [newtonRemainder_def]
  refine intervalIntegral_pos_of_pos_on hint (fun x hx ↦ ?_) hxN.1
  exact hf.pos_of_mem_Ioc ⟨hx.1, hx.2.le.trans hxN.2⟩

end QuadratureIdentities

/-! ### 2. Exact Quadrature Decomposition -/

section ExactDecomposition

/-- Splitting the full integral `∫_a^b f(x) dx` into the remainder `R_N` and the panel region
`∫_{x_N}^b f(x) dx`. -/
theorem integral_eq_newtonRemainder_add_tail {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    ∫ x in a..b, f x = newtonRemainder f a b N + ∫ x in newtonIter f a b N..b, f x := by
  rw [newtonRemainder_def]
  exact (integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc hf (left_mem_Icc.mpr hf.hab.le) (newtonIter_mem_Icc hf N))
    (intervalIntegrable_of_mem_Icc hf (newtonIter_mem_Icc hf N)
      (right_mem_Icc.mpr hf.hab.le))).symm

/-- Rewrites the panel integral `∫_{x_{n+1}}^{x_n} f(x) dx` as `T_n - E_n`. -/
theorem integral_newtonIter_eq_sub_localError (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    ∫ x in newtonIter f a b (n + 1)..newtonIter f a b n, f x =
      newtonTrapezoid f a b n - newtonLocalError f a b n := by
  rw [newtonLocalError_def]
  ring

/-- **Exact quadrature decomposition**: for every `N : ℕ`,
`∫ x in a..b, f x = Q_N - ∑ n ∈ Finset.range N, E_n + R_N`. -/
theorem exact_quadrature_decomposition {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    ∫ x in a..b, f x =
      newtonQuadrature f a b N - ∑ n ∈ Finset.range N, newtonLocalError f a b n +
        newtonRemainder f a b N := by
  have hsplit : ∫ x in a..b, f x =
      newtonRemainder f a b N + ∫ x in newtonIter f a b N..b, f x :=
    integral_eq_newtonRemainder_add_tail hf N
  have htail : ∫ x in newtonIter f a b N..b, f x =
      newtonQuadrature f a b N - ∑ n ∈ Finset.range N, newtonLocalError f a b n := by
    rw [← sum_integral_newtonIter hf N]
    simp_rw [integral_newtonIter_eq_sub_localError]
    rw [Finset.sum_sub_distrib, ← newtonQuadrature_def]
  linarith

/-- Rearrangement of the exact quadrature decomposition expressing the quadrature discrepancy
`Q_N - ∫_a^b f(x) dx` as `∑ n ∈ Finset.range N, E_n - R_N`. -/
theorem newtonQuadrature_sub_integral_eq {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    newtonQuadrature f a b N - ∫ x in a..b, f x =
      (∑ n ∈ Finset.range N, newtonLocalError f a b n) - newtonRemainder f a b N := by
  linarith [exact_quadrature_decomposition hf N]

end ExactDecomposition

/-! ### 3. Peano-Kernel Representation -/

section PeanoRepresentation

/-- The single-panel trapezoidal error functional annihilates every affine function
`x ↦ c * x + d`. -/
theorem trapezoidalRule_sub_integral_affine (c d u v : ℝ) :
    trapezoidalRule (fun x ↦ c * x + d) u v - ∫ x in u..v, (c * x + d) = 0 := by
  rw [trapezoidalRule_affine, sub_self]

/-- **Peano-kernel representation** of the local Newton quadrature error `E_n` on
`[x_{n+1}, x_n]`. -/
theorem newtonLocalError_eq_peano {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (n : ℕ) :
    newtonLocalError f a b n =
      (1 / 2) * ∫ x in newtonIter f a b (n + 1)..newtonIter f a b n,
        (x - newtonIter f a b (n + 1)) * (newtonIter f a b n - x) *
          iteratedDerivWithin 2 f (Icc a b) x := by
  rw [newtonLocalError_def, newtonTrapezoid_eq_trapezoidalRule]
  exact trapezoidalRule_sub_integral_eq_peano_of_contDiffOn hf.hab hf.contDiff
    (newtonIter_mem_Icc hf (n + 1)) (newtonIter_mem_Icc hf n) (newtonIter_succ_lt hf n).le

end PeanoRepresentation

/-! ### 4. Local Error Bounds and Convexity Overestimation -/

section LocalErrorBounds

/-- Two-sided cubic bounds on the local quadrature error `E_n` in terms of the Newton decrement
`h_n`: `(m / 12) * h_n ^ 3 ≤ E_n ≤ (M / 12) * h_n ^ 3`. -/
theorem newtonLocalError_bounds {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (n : ℕ) :
    (m / 12) * newtonDecrement f a b n ^ 3 ≤ newtonLocalError f a b n ∧
      newtonLocalError f a b n ≤ (M / 12) * newtonDecrement f a b n ^ 3 := by
  have h := peano_panel_error_bounds_of_contDiffOn hf.hab hf.contDiff hf.second_deriv_mem
    (newtonIter_mem_Icc hf (n + 1)) (newtonIter_mem_Icc hf n) (newtonIter_succ_lt hf n).le
  rw [← newtonDecrement_def, ← newtonTrapezoid_eq_trapezoidalRule, ← newtonLocalError_def] at h
  exact h

/-- Every local Newton quadrature error `E_n` is strictly positive. -/
theorem newtonLocalError_pos {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (n : ℕ) :
    0 < newtonLocalError f a b n := by
  have hm : 0 < m := hf.hm_pos
  have hdec : 0 < newtonDecrement f a b n := newtonDecrement_pos hf n
  have hlow : 0 < (m / 12) * newtonDecrement f a b n ^ 3 := by positivity
  exact hlow.trans_le (newtonLocalError_bounds hf n).1

/-- Absolute local error estimate `|E_n| ≤ (M / 12) * h_n ^ 3`. -/
theorem abs_newtonLocalError_le {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (n : ℕ) :
    |newtonLocalError f a b n| ≤ (M / 12) * newtonDecrement f a b n ^ 3 := by
  rw [abs_of_pos (newtonLocalError_pos hf n)]
  exact (newtonLocalError_bounds hf n).2

/-- On every Newton interval `[x_{n+1}, x_n]`, the local trapezoidal approximation `T_n` strictly
overestimates the exact integral `∫_{x_{n+1}}^{x_n} f(x) dx`. -/
theorem integral_lt_newtonTrapezoid {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (n : ℕ) :
    (∫ x in newtonIter f a b (n + 1)..newtonIter f a b n, f x) < newtonTrapezoid f a b n := by
  have hpos := newtonLocalError_pos hf n
  rw [newtonLocalError_def] at hpos
  linarith

/-- For any `N > 0`, the `N`-panel Newton quadrature `Q_N` strictly overestimates the exact
integral over the covered region `[x_N, b]`. -/
theorem integral_tail_lt_newtonQuadrature {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) {N : ℕ} (hN : 0 < N) :
    (∫ x in newtonIter f a b N..b, f x) < newtonQuadrature f a b N := by
  have hsum_pos : 0 < ∑ n ∈ Finset.range N, newtonLocalError f a b n :=
    Finset.sum_pos (fun n _ ↦ newtonLocalError_pos hf n) ⟨0, Finset.mem_range.mpr hN⟩
  linarith [exact_quadrature_decomposition hf N, integral_eq_newtonRemainder_add_tail hf N]

end LocalErrorBounds

end Papers.arxiv_2211_07433
