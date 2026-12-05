module

public import PaperLib.Analysis.SpecialFunctions.FourierBesselOrthogonality
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Exponential

/-!
# Discrete Hankel Transform, Pseudospectral Grid, and Cardinal Interpolation

Formalization of the discrete Hankel transform (DHT) pseudospectral collocation framework from
Sections 1 and 2 (`\label{sec:DHT}`, `\label{sec:interpolation}`) and the Appendix
(`\label{sec:proof}`) of Rundong Zhou and Nicolas Grisouard, *Spectral solver for Cauchy problems
in polar coordinates using discrete Hankel transforms* (`arXiv:2210.09736v4`).

## Indexing conventions

In the source paper, radial mode indices and pseudospectral grid indices run over `1, …, N`, and
`k_{q, j}` denotes the `j`-th positive zero of the `q`-th-order Bessel function `J_q`. Here:
- `q : ℕ` denotes the nonnegative radial Bessel order (with `besselZeroAbs (q : ℤ)` extending the
  zeros to signed azimuthal modes `q : ℤ` via `q.natAbs`, since `J_{-q}(x) = (-1)^q J_q(x)`).
- `i, j : Fin N` index the `N` radial modes and pseudospectral grid points, corresponding to the
  1-based indices `i.1 + 1, j.1 + 1 ∈ {1, …, N}`, while `Real.besselJNatZero q (N + 1)` denotes
  `k_{q, N + 1}`.

## Main declarations

* `azimuthalModeCoeff`, `azimuthalModeCoeff_eq_fourierCoeffOn`, `azimuthalModeCoeff_finset_sum`:
  azimuthal Fourier mode extraction (`\label{eq:azimuthal decompose}`) and bridge to Mathlib's
  `fourierCoeffOn`.
* `besselZeroAbs`, `fourierBesselCoeff`, `fourierBesselPartialSum`,
  `fourierBesselCoeff_partialSum`, `fourierBesselPartialSum_one`: continuous Fourier–Bessel
  coefficients (`\label{eq:basisfunction}`), finite partial sums, and homogeneous Dirichlet
  boundary vanishing at `r = 1`.
* `dhtGridPoint`, `dhtWeight`, `dhtInner`, `dhtOrthogonalityResidual`: pseudospectral radial
  grid (`\label{eq:grid}`), quadrature weights, discrete weighted inner product, and discrete
  orthogonality residual (`\label{eq:orthogonality}`).
* `dhtForward`, `dhtBackward`, `dhtMatrix`, `dhtForward_eq_transpose_mulVec`,
  `dhtBackward_eq_scaled_transpose_mulVec`, `dhtBackward_dhtForward_of_orth`,
  `dhtMatrix_transpose_mul_self_of_orth`, `isUnit_dhtMatrix_of_orth`,
  `dhtForward_eq_fourierBesselCoeff_of_orth`: forward and backward DHT (`\label{eq:forward}`,
  `\label{eq:backward}`), matrix representation `M_q`, and conditional equivalence with truncated
  Fourier–Bessel expansions (`\label{eq:equality}`).
* `cardinalFn`, `cardinalFn_one`, `cardinalFn_grid_ne`, `tendsto_cardinalFn_grid`,
  `cardinalInterp`, `cardinalInterp_one`, `tendsto_cardinalInterp_grid`, `cardinalPaper`,
  `cardinalPaper_one_ne_zero`: Fourier–Bessel cardinal interpolant (`\label{eq:cardinal}`)
  enforcing the homogeneous Dirichlet boundary condition at `r = 1`, together with the diagnostic
  unscaled variant `cardinalPaper` (`r / k_{q, N + 1}`).

## Source correspondence

* `sections/intro.tex` (`\label{eq:azimuthal decompose}`,
  `\label{eq:basisfunction}`).
* `sections/method.tex` (`\label{sec:DHT}`, `\label{eq:grid}`,
  `\label{eq:orthogonality}`, `\label{eq:forward}`, `\label{eq:backward}`,
  `\label{sec:interpolation}`, `\label{eq:cardinal}`, `\label{eq:equality}`).
* `sections/appendix.tex` (`\label{sec:proof}`).

## Axioms

All declarations are proved from standard Lean axioms.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix

namespace Papers.arxiv_2210_09736

/-! ### 1. Azimuthal Fourier Mode Decomposition -/

/-- The `q`-th azimuthal Fourier mode coefficient
`f_q(r) = (1 / (2 π)) ∫_0^{2 π} ψ(r, θ) exp(-i q θ) dθ` (`\label{eq:azimuthal decompose}`). -/
@[expose] def azimuthalModeCoeff (ψ : ℝ → ℝ → ℂ) (q : ℤ) (r : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ r θ * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))

/-- Unapplied definition of `azimuthalModeCoeff`. -/
theorem azimuthalModeCoeff_def :
    azimuthalModeCoeff = fun (ψ : ℝ → ℝ → ℂ) (q : ℤ) (r : ℝ) ↦
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ r θ * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) :=
  rfl

/-- Evaluation of `azimuthalModeCoeff`. -/
@[simp]
theorem azimuthalModeCoeff_apply (ψ : ℝ → ℝ → ℂ) (q : ℤ) (r : ℝ) :
    azimuthalModeCoeff ψ q r =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ r θ * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) :=
  rfl

/-- Symmetric finite azimuthal Fourier partial sum `∑_{q = -M}^M f_q(r) exp(i q θ)`. -/
@[expose] def azimuthalPartialSum (M : ℕ) (f : ℤ → ℝ → ℂ) (r θ : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f q r * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))

/-- Unapplied definition of `azimuthalPartialSum`. -/
theorem azimuthalPartialSum_def :
    azimuthalPartialSum = fun (M : ℕ) (f : ℤ → ℝ → ℂ) (r θ : ℝ) ↦
      ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f q r * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)) :=
  rfl

/-- Evaluation of `azimuthalPartialSum`. -/
@[simp]
theorem azimuthalPartialSum_apply (M : ℕ) (f : ℤ → ℝ → ℂ) (r θ : ℝ) :
    azimuthalPartialSum M f r θ =
      ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f q r * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)) :=
  rfl

/-- Equivalence between `azimuthalModeCoeff` and Mathlib's `fourierCoeffOn` on `[0, 2 π]`. -/
theorem azimuthalModeCoeff_eq_fourierCoeffOn (ψ : ℝ → ℝ → ℂ) (q : ℤ) (r : ℝ) :
    azimuthalModeCoeff ψ q r = fourierCoeffOn Real.two_pi_pos (ψ r) q := by
  rw [azimuthalModeCoeff_apply, fourierCoeffOn_eq_integral]
  have hsub : (2 * Real.pi - 0 : ℝ) = 2 * Real.pi := sub_zero _
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [hsub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp [hpi]
  ring

private lemma integral_exp_int_sub_mul_two_pi (m q : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ)) =
      if m = q then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hmq
  · subst hmq
    simp [Complex.real_smul]
  · have hne : Complex.I * ((m - q : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmq))
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦
          Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (t : ℂ)) /
            (Complex.I * ((m - q : ℤ) : ℂ)))
          (Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have ht : HasDerivAt (fun t : ℝ ↦ Complex.I * ((m - q : ℤ) : ℂ) * (t : ℂ))
          (Complex.I * ((m - q : ℤ) : ℂ) * 1) θ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * ((m - q : ℤ) : ℂ))
      have hexp := (Complex.hasDerivAt_exp _).comp θ ht
      refine (hexp.div_const (Complex.I * ((m - q : ℤ) : ℂ))).congr_deriv ?_
      field_simp [hne]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * ((m - q : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((m - q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (m - q)
    have h0 : Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h2pi, h0, sub_self]

/-- Exact extraction of the `q`-th azimuthal Fourier coefficient from a finite trigonometric
polynomial on `[0, 2 π]`. -/
theorem azimuthalModeCoeff_finset_sum (s : Finset ℤ) (f : ℤ → ℝ → ℂ) (q : ℤ) (r : ℝ) :
    azimuthalModeCoeff
      (fun r' θ ↦ ∑ m ∈ s, f m r' * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) q r =
      if q ∈ s then f q r else 0 := by
  rw [azimuthalModeCoeff_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ m ∈ s, f m r * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) *
        Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ m ∈ s, f m r * Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hint_m : ∀ m : ℤ, IntervalIntegrable
      (fun θ : ℝ ↦ f m r * Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ)))
      volume 0 (2 * Real.pi) := fun m ↦
    (continuous_const.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 (2 * Real.pi)
  have hint_t : ∀ t : Finset ℤ, IntervalIntegrable
      (fun θ : ℝ ↦ ∑ k ∈ t, f k r * Complex.exp (Complex.I * ((k - q : ℤ) : ℂ) * (θ : ℂ)))
      volume 0 (2 * Real.pi) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert k t hk ih_t =>
      simp_rw [Finset.sum_insert hk]
      exact (hint_m k).add ih_t
  have hint_sum : ∀ t : Finset ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ m ∈ t, f m r * Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ)) =
      ∑ m ∈ t, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f m r * Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert m t hm ih =>
      simp_rw [Finset.sum_insert hm]
      rw [intervalIntegral.integral_add (hint_m m) (hint_t t), ih]
  rw [hcongr, hint_sum]
  have hterm : ∑ m ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f m r * Complex.exp (Complex.I * ((m - q : ℤ) : ℂ) * (θ : ℂ)) =
      ∑ m ∈ s, (if m = q then f m r * (2 * Real.pi : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_int_sub_mul_two_pi]
    split_ifs <;> simp
  rw [hterm, Finset.sum_ite_eq']
  split_ifs with hqs
  · field_simp [hpi]
  · simp

/-! ### 2. Continuous Fourier–Bessel Coefficients and Partial Sums -/

/-- The `j`-th nonnegative zero `k_{q, j}` of `J_q` for any signed angular mode `q : ℤ`,
defined via `q.natAbs` since `J_{-q}(x) = (-1)^q J_q(x)`. -/
@[expose] def besselZeroAbs (q : ℤ) (j : ℕ) : ℝ :=
  Real.besselJNatZero q.natAbs j

/-- Unapplied definition of `besselZeroAbs`. -/
theorem besselZeroAbs_def :
    besselZeroAbs = fun (q : ℤ) (j : ℕ) ↦ Real.besselJNatZero q.natAbs j :=
  rfl

/-- Evaluation of `besselZeroAbs`. -/
@[simp]
theorem besselZeroAbs_apply (q : ℤ) (j : ℕ) :
    besselZeroAbs q j = Real.besselJNatZero q.natAbs j :=
  rfl

/-- On nonnegative integer orders `q : ℕ`, `besselZeroAbs (q : ℤ) j` agrees with
`Real.besselJNatZero q j`. -/
@[simp]
theorem besselZeroAbs_ofNat (q j : ℕ) :
    besselZeroAbs (q : ℤ) j = Real.besselJNatZero q j := by
  simp

/-- Symmetry `k_{-q, j} = k_{q, j}` for signed angular orders `q : ℤ`. -/
theorem besselZeroAbs_neg (q : ℤ) (j : ℕ) :
    besselZeroAbs (-q) j = besselZeroAbs q j := by
  simp [besselZeroAbs]

/-- Every positive zero `besselZeroAbs q j` (`1 ≤ j`) is a root of `Real.besselJ (q : ℝ)`. -/
theorem besselJ_int_besselZeroAbs (q : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    Real.besselJ (q : ℝ) (besselZeroAbs q j) = 0 := by
  rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
  · simp [Real.besselJ_besselJNatZero n hj]
  · have hneg := Real.besselJ_neg_int (n : ℤ) (Real.besselJNatZero n j)
    rw [Int.cast_neg, Int.cast_natCast] at hneg
    simp [besselZeroAbs, hneg, Real.besselJ_besselJNatZero n hj]

/-- Continuous Fourier–Bessel expansion coefficient
`a_{q, j} = (2 / J_{q + 1}(k_{q, j})^2) ∫_0^1 r f(r) J_q(k_{q, j} r) dr`
(`\label{eq:basisfunction}`). -/
@[expose] def fourierBesselCoeff (q : ℕ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (2 / Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q j) ^ 2) *
    ∫ r in (0 : ℝ)..1, r * f r * Real.besselJ (q : ℝ) (Real.besselJNatZero q j * r)

/-- Unapplied definition of `fourierBesselCoeff`. -/
theorem fourierBesselCoeff_def :
    fourierBesselCoeff = fun (q : ℕ) (f : ℝ → ℝ) (j : ℕ) ↦
      (2 / Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q j) ^ 2) *
        ∫ r in (0 : ℝ)..1, r * f r * Real.besselJ (q : ℝ) (Real.besselJNatZero q j * r) :=
  rfl

/-- Evaluation of `fourierBesselCoeff`. -/
@[simp]
theorem fourierBesselCoeff_apply (q : ℕ) (f : ℝ → ℝ) (j : ℕ) :
    fourierBesselCoeff q f j =
      (2 / Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q j) ^ 2) *
        ∫ r in (0 : ℝ)..1, r * f r * Real.besselJ (q : ℝ) (Real.besselJNatZero q j * r) :=
  rfl

/-- `N`-term truncated Fourier–Bessel radial expansion
`f_q^N(r) = ∑_{j = 1}^N a_j J_q(k_{q, j} r)` (`\label{eq:cardinal_error}`). -/
@[expose] def fourierBesselPartialSum (q N : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, a j * Real.besselJ (q : ℝ) (Real.besselJNatZero q j * r)

/-- Unapplied definition of `fourierBesselPartialSum`. -/
theorem fourierBesselPartialSum_def :
    fourierBesselPartialSum = fun (q N : ℕ) (a : ℕ → ℝ) (r : ℝ) ↦
      ∑ j ∈ Finset.Icc 1 N, a j * Real.besselJ (q : ℝ) (Real.besselJNatZero q j * r) :=
  rfl

/-- Evaluation of `fourierBesselPartialSum`. -/
@[simp]
theorem fourierBesselPartialSum_apply (q N : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    fourierBesselPartialSum q N a r =
      ∑ j ∈ Finset.Icc 1 N, a j * Real.besselJ (q : ℝ) (Real.besselJNatZero q j * r) :=
  rfl

/-- Every finite Fourier–Bessel partial sum satisfies the homogeneous Dirichlet boundary
condition `f_q^N(1) = 0`. -/
theorem fourierBesselPartialSum_one (q N : ℕ) (a : ℕ → ℝ) :
    fourierBesselPartialSum q N a 1 = 0 := by
  rw [fourierBesselPartialSum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [mul_one, Real.besselJ_besselJNatZero q (Finset.mem_Icc.mp hj).1, mul_zero]

/-- Continuous Fourier–Bessel coefficient extraction on `fourierBesselPartialSum`. -/
theorem fourierBesselCoeff_partialSum (q N : ℕ) (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    fourierBesselCoeff q (fourierBesselPartialSum q N a) k =
      if k ∈ Finset.Icc 1 N then a k else 0 := by
  rw [fourierBesselCoeff_apply]
  exact Real.fourierBesselCoeff_finset_sum q (Finset.Icc 1 N)
    (fun m hm ↦ (Finset.mem_Icc.mp hm).1) a hk

/-! ### 3. Pseudospectral Grid, Quadrature Weights, and Discrete Inner Product -/

/-- Pseudospectral collocation grid point `r_{q, i + 1} = k_{q, i + 1} / k_{q, N + 1}` on `(0, 1)`
(`\label{eq:grid}`). -/
@[expose] def dhtGridPoint (q N : ℕ) (i : Fin N) : ℝ :=
  Real.besselJNatZero q (i.1 + 1) / Real.besselJNatZero q (N + 1)

/-- Unapplied definition of `dhtGridPoint`. -/
theorem dhtGridPoint_def :
    dhtGridPoint = fun (q N : ℕ) (i : Fin N) ↦
      Real.besselJNatZero q (i.1 + 1) / Real.besselJNatZero q (N + 1) :=
  rfl

/-- Evaluation of `dhtGridPoint`. -/
@[simp]
theorem dhtGridPoint_apply (q N : ℕ) (i : Fin N) :
    dhtGridPoint q N i = Real.besselJNatZero q (i.1 + 1) / Real.besselJNatZero q (N + 1) :=
  rfl

/-- Every pseudospectral grid point is strictly positive. -/
theorem dhtGridPoint_pos (q N : ℕ) (i : Fin N) : 0 < dhtGridPoint q N i :=
  div_pos (Real.besselJNatZero_pos q (Nat.succ_pos _))
    (Real.besselJNatZero_pos q (Nat.succ_pos _))

/-- Every pseudospectral grid point lies strictly inside `(0, 1)`. -/
theorem dhtGridPoint_lt_one (q N : ℕ) (i : Fin N) : dhtGridPoint q N i < 1 := by
  rw [dhtGridPoint_apply, div_lt_one (Real.besselJNatZero_pos q (Nat.succ_pos _))]
  exact Real.strictMono_besselJNatZero q (Nat.succ_lt_succ i.2)

/-- Strict monotonicity of the pseudospectral grid points `r_{q, 1} < … < r_{q, N}`. -/
theorem strictMono_dhtGridPoint (q N : ℕ) : StrictMono (dhtGridPoint q N) := by
  intro i j hij
  rw [dhtGridPoint_apply, dhtGridPoint_apply]
  refine div_lt_div_of_pos_right ?_ (Real.besselJNatZero_pos q (Nat.succ_pos _))
  exact Real.strictMono_besselJNatZero q (Nat.succ_lt_succ hij)

/-- The Dirichlet boundary `r = 1` does not belong to the pseudospectral grid. -/
theorem one_notMem_range_dhtGridPoint (q N : ℕ) :
    (1 : ℝ) ∉ Set.range (dhtGridPoint q N) := by
  rintro ⟨i, hi⟩
  exact (dhtGridPoint_lt_one q N i).ne hi

/-- Quadrature weight `w_{q, i + 1} = 2 / (k_{q, N + 1}^2 J_{q + 1}(k_{q, i + 1})^2)`
(`\label{sec:DHT}`). -/
@[expose] def dhtWeight (q N : ℕ) (i : Fin N) : ℝ :=
  2 / (Real.besselJNatZero q (N + 1) ^ 2 *
    Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ^ 2)

/-- Unapplied definition of `dhtWeight`. -/
theorem dhtWeight_def :
    dhtWeight = fun (q N : ℕ) (i : Fin N) ↦
      2 / (Real.besselJNatZero q (N + 1) ^ 2 *
        Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ^ 2) :=
  rfl

/-- Evaluation of `dhtWeight`. -/
@[simp]
theorem dhtWeight_apply (q N : ℕ) (i : Fin N) :
    dhtWeight q N i =
      2 / (Real.besselJNatZero q (N + 1) ^ 2 *
        Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ^ 2) :=
  rfl

/-- Every DHT quadrature weight is strictly positive. -/
theorem dhtWeight_pos (q N : ℕ) (i : Fin N) : 0 < dhtWeight q N i := by
  rw [dhtWeight_apply]
  have hk : 0 < Real.besselJNatZero q (N + 1) := Real.besselJNatZero_pos q (Nat.succ_pos _)
  have hj : Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ≠ 0 :=
    Real.besselJ_succ_besselJNatZero_ne_zero q (Nat.succ_pos _)
  positivity

/-- Discrete weighted inner product `(f, g)_q = ∑_{i = 1}^N w_{q, i} f(r_{q, i}) g(r_{q, i})`
(`\label{sec:DHT}`). -/
@[expose] def dhtInner (q N : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ∑ i : Fin N, dhtWeight q N i * f (dhtGridPoint q N i) * g (dhtGridPoint q N i)

/-- Unapplied definition of `dhtInner`. -/
theorem dhtInner_def :
    dhtInner = fun (q N : ℕ) (f g : ℝ → ℝ) ↦
      ∑ i : Fin N, dhtWeight q N i * f (dhtGridPoint q N i) * g (dhtGridPoint q N i) :=
  rfl

/-- Evaluation of `dhtInner`. -/
@[simp]
theorem dhtInner_apply (q N : ℕ) (f g : ℝ → ℝ) :
    dhtInner q N f g =
      ∑ i : Fin N, dhtWeight q N i * f (dhtGridPoint q N i) * g (dhtGridPoint q N i) :=
  rfl

/-- Symmetry of `dhtInner`. -/
theorem dhtInner_comm (q N : ℕ) (f g : ℝ → ℝ) :
    dhtInner q N f g = dhtInner q N g f := by
  simp only [dhtInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `(f, f)_q`. -/
theorem dhtInner_self_nonneg (q N : ℕ) (f : ℝ → ℝ) :
    0 ≤ dhtInner q N f f := by
  rw [dhtInner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hw := (dhtWeight_pos q N i).le
  have hsq : 0 ≤ f (dhtGridPoint q N i) * f (dhtGridPoint q N i) := mul_self_nonneg _
  nlinarith

/-- Left additivity of `dhtInner`. -/
theorem dhtInner_add_left (q N : ℕ) (f₁ f₂ g : ℝ → ℝ) :
    dhtInner q N (fun r ↦ f₁ r + f₂ r) g = dhtInner q N f₁ g + dhtInner q N f₂ g := by
  simp only [dhtInner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left homogeneity of `dhtInner`. -/
theorem dhtInner_smul_left (q N : ℕ) (c : ℝ) (f g : ℝ → ℝ) :
    dhtInner q N (fun r ↦ c * f r) g = c * dhtInner q N f g := by
  simp only [dhtInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Normalized discrete inner product
`(2 / J_{q + 1}(k_{q, m + 1})^2) (φ_{q, m + 1}, φ_{q, n + 1})_q`
appearing in `\label{eq:orthogonality}`. -/
@[expose] def dhtOrthogonalityResidual (q N : ℕ) (m n : Fin N) : ℝ :=
  (2 / Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (m.1 + 1)) ^ 2) *
    dhtInner q N
      (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r))
      (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (n.1 + 1) * r))

/-- Unapplied definition of `dhtOrthogonalityResidual`. -/
theorem dhtOrthogonalityResidual_def :
    dhtOrthogonalityResidual = fun (q N : ℕ) (m n : Fin N) ↦
      (2 / Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (m.1 + 1)) ^ 2) *
        dhtInner q N
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r))
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (n.1 + 1) * r)) :=
  rfl

/-- Evaluation of `dhtOrthogonalityResidual`. -/
@[simp]
theorem dhtOrthogonalityResidual_apply (q N : ℕ) (m n : Fin N) :
    dhtOrthogonalityResidual q N m n =
      (2 / Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (m.1 + 1)) ^ 2) *
        dhtInner q N
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r))
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (n.1 + 1) * r)) :=
  rfl

/-! ### 4. Forward and Backward Discrete Hankel Transforms and Matrix Form -/

/-- Forward discrete Hankel transform `F_{q, j + 1} = (f, J_q(k_{q, j + 1} ·))_q`
(`\label{eq:forward}`). -/
@[expose] def dhtForward (q N : ℕ) (f : ℝ → ℝ) (j : Fin N) : ℝ :=
  dhtInner q N f (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * r))

/-- Unapplied definition of `dhtForward`. -/
theorem dhtForward_def :
    dhtForward = fun (q N : ℕ) (f : ℝ → ℝ) (j : Fin N) ↦
      dhtInner q N f (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * r)) :=
  rfl

/-- Evaluation of `dhtForward`. -/
@[simp]
theorem dhtForward_apply (q N : ℕ) (f : ℝ → ℝ) (j : Fin N) :
    dhtForward q N f j =
      dhtInner q N f (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * r)) :=
  rfl

/-- Expanded sum formula `\label{eq:forward}` for `dhtForward`. -/
theorem dhtForward_eq (q N : ℕ) (f : ℝ → ℝ) (j : Fin N) :
    dhtForward q N f j =
      (2 / Real.besselJNatZero q (N + 1) ^ 2) *
        ∑ i : Fin N,
          (Real.besselJ (q : ℝ)
            (Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
              Real.besselJNatZero q (N + 1)) /
            Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ^ 2) *
            f (dhtGridPoint q N i) := by
  rw [dhtForward_apply, dhtInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dhtWeight_apply, dhtGridPoint_apply]
  have harg : Real.besselJNatZero q (j.1 + 1) *
      (Real.besselJNatZero q (i.1 + 1) / Real.besselJNatZero q (N + 1)) =
      Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
        Real.besselJNatZero q (N + 1) := by ring
  rw [harg]
  ring

/-- Backward discrete Hankel transform recovering grid values from DHT coefficients
(`\label{eq:backward}`). -/
@[expose] def dhtBackward (q N : ℕ) (F : Fin N → ℝ) (i : Fin N) : ℝ :=
  2 * ∑ j : Fin N,
    (Real.besselJ (q : ℝ)
      (Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
        Real.besselJNatZero q (N + 1)) /
      Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (j.1 + 1)) ^ 2) * F j

/-- Unapplied definition of `dhtBackward`. -/
theorem dhtBackward_def :
    dhtBackward = fun (q N : ℕ) (F : Fin N → ℝ) (i : Fin N) ↦
      2 * ∑ j : Fin N,
        (Real.besselJ (q : ℝ)
          (Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
            Real.besselJNatZero q (N + 1)) /
          Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (j.1 + 1)) ^ 2) * F j :=
  rfl

/-- Evaluation of `dhtBackward`. -/
@[simp]
theorem dhtBackward_apply (q N : ℕ) (F : Fin N → ℝ) (i : Fin N) :
    dhtBackward q N F i =
      2 * ∑ j : Fin N,
        (Real.besselJ (q : ℝ)
          (Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
            Real.besselJNatZero q (N + 1)) /
          Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (j.1 + 1)) ^ 2) * F j :=
  rfl

/-- Discrete Hankel transform matrix `M_{q, ij} = φ_{q, i + 1}(r_{q, j + 1}) w_{q, i + 1}`
(`\label{sec:DHT}`). -/
@[expose] def dhtMatrix (q N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    2 * Real.besselJ (q : ℝ)
      (Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
        Real.besselJNatZero q (N + 1)) /
      (Real.besselJNatZero q (N + 1) ^ 2 *
        Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ^ 2)

/-- Unapplied definition of `dhtMatrix`. -/
theorem dhtMatrix_def :
    dhtMatrix = fun (q N : ℕ) ↦
      Matrix.of fun (i j : Fin N) ↦
        2 * Real.besselJ (q : ℝ)
          (Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
            Real.besselJNatZero q (N + 1)) /
          (Real.besselJNatZero q (N + 1) ^ 2 *
            Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ^ 2) :=
  rfl

/-- Entrywise evaluation of `dhtMatrix`. -/
@[simp]
theorem dhtMatrix_apply (q N : ℕ) (i j : Fin N) :
    dhtMatrix q N i j =
      2 * Real.besselJ (q : ℝ)
        (Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
          Real.besselJNatZero q (N + 1)) /
        (Real.besselJNatZero q (N + 1) ^ 2 *
          Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)) ^ 2) :=
  rfl

/-- Matrix-vector form of the forward DHT: `F_q = M_qᵀ f_q`. -/
theorem dhtForward_eq_transpose_mulVec (q N : ℕ) (f : ℝ → ℝ) :
    (fun j ↦ dhtForward q N f j) =
      (dhtMatrix q N)ᵀ *ᵥ (fun i ↦ f (dhtGridPoint q N i)) := by
  ext j
  rw [dhtForward_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, dhtMatrix_apply]
  ring

/-- Matrix-vector form of the backward DHT: `f_q = k_{q, N + 1}^2 M_qᵀ F_q`. -/
theorem dhtBackward_eq_scaled_transpose_mulVec (q N : ℕ) (F : Fin N → ℝ) :
    (fun i ↦ dhtBackward q N F i) =
      (Real.besselJNatZero q (N + 1) ^ 2) • ((dhtMatrix q N)ᵀ *ᵥ F) := by
  ext i
  simp only [dhtBackward_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, dhtMatrix_apply]
  have hk : Real.besselJNatZero q (N + 1) ≠ 0 :=
    (Real.besselJNatZero_pos q (Nat.succ_pos _)).ne'
  field_simp [hk]

/-- Exact composition identity relating `dhtBackward ∘ dhtForward` to `dhtOrthogonalityResidual`
(`\label{sec:proof}`). -/
theorem dhtBackward_dhtForward_eq_sum_residual (q N : ℕ) (f : ℝ → ℝ) (i : Fin N) :
    dhtBackward q N (dhtForward q N f) i =
      ∑ m : Fin N, f (dhtGridPoint q N m) * dhtOrthogonalityResidual q N m i := by
  simp only [dhtBackward_apply, dhtForward_apply, dhtInner_apply, dhtOrthogonalityResidual_apply,
    dhtWeight_apply, dhtGridPoint_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : Real.besselJNatZero q (j.1 + 1) *
      (Real.besselJNatZero q (m.1 + 1) / Real.besselJNatZero q (N + 1)) =
      Real.besselJNatZero q (m.1 + 1) *
        (Real.besselJNatZero q (j.1 + 1) / Real.besselJNatZero q (N + 1)) := by ring
  have h2 : Real.besselJNatZero q (i.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
      Real.besselJNatZero q (N + 1) =
      Real.besselJNatZero q (i.1 + 1) *
        (Real.besselJNatZero q (j.1 + 1) / Real.besselJNatZero q (N + 1)) := by ring
  rw [h1, h2]
  ring

/-- Conditional exact inversion of the forward DHT by the backward DHT under discrete
orthogonality (`\label{eq:orthogonality}`). -/
theorem dhtBackward_dhtForward_of_orth (q N : ℕ)
    (horth : ∀ m n : Fin N, dhtOrthogonalityResidual q N m n = if m = n then 1 else 0)
    (f : ℝ → ℝ) (i : Fin N) :
    dhtBackward q N (dhtForward q N f) i = f (dhtGridPoint q N i) := by
  rw [dhtBackward_dhtForward_eq_sum_residual]
  have hterm : ∑ m : Fin N, f (dhtGridPoint q N m) * dhtOrthogonalityResidual q N m i =
      ∑ m : Fin N, (if m = i then f (dhtGridPoint q N m) else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [horth m i]
    split_ifs <;> ring
  rw [hterm, Finset.sum_ite_eq']
  simp

/-- Conditional matrix inversion identity `k_{q, N + 1}^2 M_qᵀ M_qᵀ = I` under discrete
orthogonality (`\label{sec:DHT}`). -/
theorem dhtMatrix_transpose_mul_self_of_orth (q N : ℕ)
    (horth : ∀ m n : Fin N, dhtOrthogonalityResidual q N m n = if m = n then 1 else 0) :
    (Real.besselJNatZero q (N + 1) ^ 2) • ((dhtMatrix q N)ᵀ * (dhtMatrix q N)ᵀ) = 1 := by
  ext i m
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.one_apply]
  have hk : Real.besselJNatZero q (N + 1) ≠ 0 :=
    (Real.besselJNatZero_pos q (Nat.succ_pos _)).ne'
  have hentry : (Real.besselJNatZero q (N + 1) ^ 2) *
      ∑ j : Fin N, (dhtMatrix q N)ᵀ i j * (dhtMatrix q N)ᵀ j m =
      dhtOrthogonalityResidual q N m i := by
    rw [dhtOrthogonalityResidual_apply, dhtInner_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, dhtMatrix_apply, dhtMatrix_apply,
      dhtWeight_apply, dhtGridPoint_apply]
    have h1 : Real.besselJNatZero q (j.1 + 1) * Real.besselJNatZero q (i.1 + 1) /
        Real.besselJNatZero q (N + 1) =
        Real.besselJNatZero q (i.1 + 1) *
          (Real.besselJNatZero q (j.1 + 1) / Real.besselJNatZero q (N + 1)) := by ring
    have h2 : Real.besselJNatZero q (m.1 + 1) * Real.besselJNatZero q (j.1 + 1) /
        Real.besselJNatZero q (N + 1) =
        Real.besselJNatZero q (m.1 + 1) *
          (Real.besselJNatZero q (j.1 + 1) / Real.besselJNatZero q (N + 1)) := by ring
    rw [h1, h2]
    field_simp [hk]
  rw [hentry, horth m i]
  by_cases him : i = m
  · subst him; simp
  · have hmi : m ≠ i := Ne.symm him
    simp [him, hmi]

/-- Conditional invertibility of the DHT matrix `M_q` under discrete orthogonality. -/
theorem isUnit_dhtMatrix_of_orth (q N : ℕ)
    (horth : ∀ m n : Fin N, dhtOrthogonalityResidual q N m n = if m = n then 1 else 0) :
    IsUnit (dhtMatrix q N) := by
  have hmul : (dhtMatrix q N)ᵀ *
      ((Real.besselJNatZero q (N + 1) ^ 2) • (dhtMatrix q N)ᵀ) = 1 := by
    rw [Matrix.mul_smul, dhtMatrix_transpose_mul_self_of_orth q N horth]
  have hdet : IsUnit (dhtMatrix q N).det := by
    rw [← Matrix.det_transpose]
    refine isUnit_iff_exists_inv.mpr
      ⟨((Real.besselJNatZero q (N + 1) ^ 2) • (dhtMatrix q N)ᵀ).det, ?_⟩
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det (dhtMatrix q N)).mpr hdet

/-- Conditional recovery of the exact Fourier–Bessel coefficients `a_{q, j + 1}` from the
forward DHT of a truncated Fourier–Bessel sum (`\label{eq:equality}`, `\label{sec:proof}`). -/
theorem dhtForward_eq_fourierBesselCoeff_of_orth (q N : ℕ)
    (horth : ∀ m n : Fin N, dhtOrthogonalityResidual q N m n = if m = n then 1 else 0)
    (a : ℕ → ℝ) (j : Fin N) :
    dhtForward q N (fourierBesselPartialSum q N a) j =
      (Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (j.1 + 1)) ^ 2 / 2) * a (j.1 + 1) := by
  rw [dhtForward_apply, dhtInner_apply]
  have hrewrite : ∑ i : Fin N,
      dhtWeight q N i * fourierBesselPartialSum q N a (dhtGridPoint q N i) *
        Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * dhtGridPoint q N i) =
      ∑ m : Fin N, a (m.1 + 1) *
        dhtInner q N
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r))
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * r)) := by
    have hsum_fin : ∀ r : ℝ, fourierBesselPartialSum q N a r =
        ∑ m : Fin N, a (m.1 + 1) *
          Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r) := by
      intro r
      rw [fourierBesselPartialSum_apply]
      refine Finset.sum_bij (fun (m : ℕ) (hm : m ∈ Finset.Icc 1 N) ↦
          (⟨m - 1, by
            have h := Finset.mem_Icc.mp hm
            omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_univ _
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 := (Finset.mem_Icc.mp hm₁).1
        have h2 := (Finset.mem_Icc.mp hm₂).1
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega
      · intro m _
        refine ⟨m.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, m.2⟩, ?_⟩
        ext; simp
      · intro m hm
        have h1 := (Finset.mem_Icc.mp hm).1
        have hsub : m - 1 + 1 = m := Nat.sub_add_cancel h1
        rw [hsub]
    simp_rw [hsum_fin, dhtInner_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrewrite]
  have hterm : ∑ m : Fin N, a (m.1 + 1) *
      dhtInner q N
        (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r))
        (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * r)) =
      ∑ m : Fin N,
        (if m = j then
          (Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (m.1 + 1)) ^ 2 / 2) * a (m.1 + 1)
        else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hres := horth m j
    rw [dhtOrthogonalityResidual_apply] at hres
    have hj_ne : Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (m.1 + 1)) ≠ 0 :=
      Real.besselJ_succ_besselJNatZero_ne_zero q (Nat.succ_pos _)
    have hinner : dhtInner q N
        (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r))
        (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * r)) =
        (Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (m.1 + 1)) ^ 2 / 2) *
          (if m = j then 1 else 0) := by
      rw [← hres]
      field_simp [hj_ne]
    rw [hinner]
    split_ifs <;> ring
  rw [hterm, Finset.sum_ite_eq']
  simp

/-! ### 5. Cardinal Functions and Repaired Sampling Formula -/

/-- Diagnostic unscaled cardinal expression (with `r / k_{q, N + 1}`), which fails to vanish at
`r = 1` (whereas v4 Eq. `\label{eq:cardinal}` already uses `r * k_{q, N + 1}`, matching
`cardinalFn`). -/
@[expose] def cardinalPaper (q N : ℕ) (i : Fin N) (r : ℝ) : ℝ :=
  2 * Real.besselJNatZero q (i.1 + 1) /
      (Real.besselJNatZero q (i.1 + 1) ^ 2 - (r / Real.besselJNatZero q (N + 1)) ^ 2) *
    (Real.besselJ (q : ℝ) (r / Real.besselJNatZero q (N + 1)) /
      Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)))

/-- Unapplied definition of `cardinalPaper`. -/
theorem cardinalPaper_def :
    cardinalPaper = fun (q N : ℕ) (i : Fin N) (r : ℝ) ↦
      2 * Real.besselJNatZero q (i.1 + 1) /
          (Real.besselJNatZero q (i.1 + 1) ^ 2 - (r / Real.besselJNatZero q (N + 1)) ^ 2) *
        (Real.besselJ (q : ℝ) (r / Real.besselJNatZero q (N + 1)) /
          Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1))) :=
  rfl

/-- Evaluation of `cardinalPaper`. -/
@[simp]
theorem cardinalPaper_apply (q N : ℕ) (i : Fin N) (r : ℝ) :
    cardinalPaper q N i r =
      2 * Real.besselJNatZero q (i.1 + 1) /
          (Real.besselJNatZero q (i.1 + 1) ^ 2 - (r / Real.besselJNatZero q (N + 1)) ^ 2) *
        (Real.besselJ (q : ℝ) (r / Real.besselJNatZero q (N + 1)) /
          Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1))) :=
  rfl

/-- Explicit boundary failure of `cardinalPaper` at `r = 1` for `q = 0, N = 1`. -/
theorem cardinalPaper_one_ne_zero :
    cardinalPaper 0 1 ⟨0, Nat.zero_lt_one⟩ 1 ≠ 0 := by
  rw [cardinalPaper_apply]
  have hk1_gt_two : (2 : ℝ) < Real.besselJNatZero 0 1 := by
    have h := Real.two_mul_sqrt_lt_besselJOrderZero_one (by norm_num : (-1 : ℝ) < ((0 : ℕ) : ℝ))
    rw [Real.besselJOrderZero_natCast] at h
    simpa using h
  have hk1_lt_hk2 : Real.besselJNatZero 0 1 < Real.besselJNatZero 0 2 :=
    Real.strictMono_besselJNatZero 0 (by omega)
  have hk1_pos : 0 < Real.besselJNatZero 0 1 := by linarith
  have hk2_pos : 0 < Real.besselJNatZero 0 2 := by linarith
  have hinv_lt_one : 1 / Real.besselJNatZero 0 2 < 1 := by
    rw [div_lt_one hk2_pos]
    linarith
  have hden_ne : Real.besselJNatZero 0 1 ^ 2 - (1 / Real.besselJNatZero 0 2) ^ 2 ≠ 0 := by
    have hsq : (1 / Real.besselJNatZero 0 2) ^ 2 < Real.besselJNatZero 0 1 ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos (by positivity), abs_of_pos hk1_pos]
        linarith)
    linarith
  have hj0_ne : Real.besselJ ((0 : ℕ) : ℝ) (1 / Real.besselJNatZero 0 2) ≠ 0 := by
    intro hz
    rcases (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 0 (by positivity)).mp hz with
      ⟨m, hm, heq⟩
    have hk1_le : Real.besselJNatZero 0 1 ≤ Real.besselJNatZero 0 m :=
      (Real.strictMono_besselJNatZero 0).monotone hm
    linarith
  have hj1_ne : Real.besselJ ((0 : ℕ) + 1 : ℝ) (Real.besselJNatZero 0 1) ≠ 0 :=
    Real.besselJ_succ_besselJNatZero_ne_zero 0 (by omega)
  refine mul_ne_zero ?_ ?_
  · exact div_ne_zero (mul_ne_zero two_ne_zero hk1_pos.ne') hden_ne
  · exact div_ne_zero hj0_ne hj1_ne

/-- Rescaled Fourier–Bessel cardinal function
`C_{q, i + 1}(r) = (2 k_{q, i + 1} / (k_{q, i + 1}^2 - (r k_{q, N + 1})^2))`
`· (J_q(r k_{q, N + 1}) / J_{q + 1}(k_{q, i + 1}))` on `[0, 1]`. -/
@[expose] def cardinalFn (q N : ℕ) (i : Fin N) (r : ℝ) : ℝ :=
  2 * Real.besselJNatZero q (i.1 + 1) /
      (Real.besselJNatZero q (i.1 + 1) ^ 2 - (r * Real.besselJNatZero q (N + 1)) ^ 2) *
    (Real.besselJ (q : ℝ) (r * Real.besselJNatZero q (N + 1)) /
      Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)))

/-- Unapplied definition of `cardinalFn`. -/
theorem cardinalFn_def :
    cardinalFn = fun (q N : ℕ) (i : Fin N) (r : ℝ) ↦
      2 * Real.besselJNatZero q (i.1 + 1) /
          (Real.besselJNatZero q (i.1 + 1) ^ 2 - (r * Real.besselJNatZero q (N + 1)) ^ 2) *
        (Real.besselJ (q : ℝ) (r * Real.besselJNatZero q (N + 1)) /
          Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1))) :=
  rfl

/-- Evaluation of `cardinalFn`. -/
@[simp]
theorem cardinalFn_apply (q N : ℕ) (i : Fin N) (r : ℝ) :
    cardinalFn q N i r =
      2 * Real.besselJNatZero q (i.1 + 1) /
          (Real.besselJNatZero q (i.1 + 1) ^ 2 - (r * Real.besselJNatZero q (N + 1)) ^ 2) *
        (Real.besselJ (q : ℝ) (r * Real.besselJNatZero q (N + 1)) /
          Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1))) :=
  rfl

/-- Each rescaled cardinal function vanishes at the Dirichlet boundary `r = 1`. -/
theorem cardinalFn_one (q N : ℕ) (i : Fin N) :
    cardinalFn q N i 1 = 0 := by
  rw [cardinalFn_apply, one_mul, Real.besselJ_besselJNatZero q (Nat.succ_pos _), zero_div, mul_zero]

/-- Cardinal Kronecker-delta vanishing `C_{q, i + 1}(r_{q, j + 1}) = 0` for `j ≠ i`. -/
theorem cardinalFn_grid_ne (q N : ℕ) {i j : Fin N} (hji : j ≠ i) :
    cardinalFn q N i (dhtGridPoint q N j) = 0 := by
  have _ := hji
  rw [cardinalFn_apply, dhtGridPoint_apply]
  have hkN : Real.besselJNatZero q (N + 1) ≠ 0 :=
    (Real.besselJNatZero_pos q (Nat.succ_pos _)).ne'
  have hmul : Real.besselJNatZero q (j.1 + 1) / Real.besselJNatZero q (N + 1) *
      Real.besselJNatZero q (N + 1) = Real.besselJNatZero q (j.1 + 1) :=
    div_mul_cancel₀ _ hkN
  rw [hmul, Real.besselJ_besselJNatZero q (Nat.succ_pos _), zero_div, mul_zero]

/-- Removable-singularity limit `lim_{r → r_{q, i + 1}} C_{q, i + 1}(r) = 1`
establishing the Kronecker-delta interpolation property at `r = r_{q, i + 1}`. -/
theorem tendsto_cardinalFn_grid (q N : ℕ) (i : Fin N) :
    Tendsto (cardinalFn q N i) (𝓝[≠] (dhtGridPoint q N i)) (𝓝 1) := by
  set k_i : ℝ := Real.besselJNatZero q (i.1 + 1)
  set k_N : ℝ := Real.besselJNatZero q (N + 1)
  set J1 : ℝ := Real.besselJ ((q : ℝ) + 1) k_i
  set r0 : ℝ := dhtGridPoint q N i
  have hk_i_pos : 0 < k_i := Real.besselJNatZero_pos q (Nat.succ_pos _)
  have hk_N_pos : 0 < k_N := Real.besselJNatZero_pos q (Nat.succ_pos _)
  have hJ1_ne : J1 ≠ 0 := Real.besselJ_succ_besselJNatZero_ne_zero q (Nat.succ_pos _)
  have hr0_mul : r0 * k_N = k_i := div_mul_cancel₀ _ hk_N_pos.ne'
  have hJ_r0 : Real.besselJ (q : ℝ) (r0 * k_N) = 0 := by
    rw [hr0_mul]
    exact Real.besselJ_besselJNatZero q (Nat.succ_pos _)
  have hderiv_J : HasDerivAt (Real.besselJ (q : ℝ)) (-J1) k_i := by
    have h := (Real.analyticAt_besselJ_natCast q k_i).differentiableAt.hasDerivAt
    rwa [Real.deriv_besselJ_besselJNatZero q (Nat.succ_pos _)] at h
  have hderiv_g : HasDerivAt (fun r : ℝ ↦ Real.besselJ (q : ℝ) (r * k_N)) (-J1 * k_N) r0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ r * k_N) (1 * k_N) r0 :=
      (hasDerivAt_id' r0).mul_const k_N
    have hcomp := (hr0_mul ▸ hderiv_J).comp r0 hlin
    rw [one_mul] at hcomp
    exact hcomp
  have hslop : Tendsto (slope (fun r : ℝ ↦ Real.besselJ (q : ℝ) (r * k_N)) r0)
      (𝓝[≠] r0) (𝓝 (-J1 * k_N)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv_g
  have hpref : Tendsto (fun r : ℝ ↦ -2 * k_i / (k_N ^ 2 * (r + r0) * J1))
      (𝓝[≠] r0) (𝓝 (-2 * k_i / (k_N ^ 2 * (r0 + r0) * J1))) := by
    have hden_ne : k_N ^ 2 * (r0 + r0) * J1 ≠ 0 := by
      have hr0_pos : 0 < r0 := dhtGridPoint_pos q N i
      positivity
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact tendsto_const_nhds.div
      ((tendsto_const_nhds.mul (tendsto_id.add tendsto_const_nhds)).mul tendsto_const_nhds)
      hden_ne
  have hprod := hpref.mul hslop
  have hlim : (-2 * k_i / (k_N ^ 2 * (r0 + r0) * J1)) * (-J1 * k_N) = 1 := by
    have h2r0 : k_N ^ 2 * (r0 + r0) * J1 = 2 * k_N * k_i * J1 := by
      calc
        k_N ^ 2 * (r0 + r0) * J1 = 2 * k_N * (r0 * k_N) * J1 := by ring
        _ = 2 * k_N * k_i * J1 := by rw [hr0_mul]
    rw [h2r0]
    field_simp [hk_i_pos.ne', hk_N_pos.ne', hJ1_ne]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_ne : r - r0 ≠ 0 := sub_ne_zero.mpr hr
  rw [cardinalFn_apply, slope_def_field, hJ_r0, sub_zero]
  change (-2 * k_i / (k_N ^ 2 * (r + r0) * J1)) *
      (Real.besselJ (q : ℝ) (r * k_N) / (r - r0)) =
    2 * k_i / (k_i ^ 2 - (r * k_N) ^ 2) * (Real.besselJ (q : ℝ) (r * k_N) / J1)
  have hfac : k_i ^ 2 - (r * k_N) ^ 2 = -(k_N ^ 2 * (r + r0) * (r - r0)) := by
    calc
      k_i ^ 2 - (r * k_N) ^ 2 = (r0 * k_N) ^ 2 - (r * k_N) ^ 2 := by rw [hr0_mul]
      _ = -(k_N ^ 2 * (r + r0) * (r - r0)) := by ring
  by_cases hsum : r + r0 = 0
  · have hki0 : k_i ^ 2 - (r * k_N) ^ 2 = 0 := by rw [hfac, hsum]; ring
    simp [hsum, hki0]
  · rw [hfac]
    field_simp [hJ1_ne, hk_N_pos.ne', hsum, hr_ne]

/-- Cardinal interpolant `S_q^N(r) = ∑_{i = 1}^N f(r_{q, i}) C_{q, i}(r)` reconstructing a
radial function from its pseudospectral grid samples (`\label{eq:cardinal_error}`). -/
@[expose] def cardinalInterp (q N : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin N, f (dhtGridPoint q N i) * cardinalFn q N i r

/-- Unapplied definition of `cardinalInterp`. -/
theorem cardinalInterp_def :
    cardinalInterp = fun (q N : ℕ) (f : ℝ → ℝ) (r : ℝ) ↦
      ∑ i : Fin N, f (dhtGridPoint q N i) * cardinalFn q N i r :=
  rfl

/-- Evaluation of `cardinalInterp`. -/
@[simp]
theorem cardinalInterp_apply (q N : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    cardinalInterp q N f r =
      ∑ i : Fin N, f (dhtGridPoint q N i) * cardinalFn q N i r :=
  rfl

/-- The cardinal interpolant automatically satisfies the homogeneous Dirichlet boundary condition
`S_q^N(1) = 0`. -/
theorem cardinalInterp_one (q N : ℕ) (f : ℝ → ℝ) :
    cardinalInterp q N f 1 = 0 := by
  rw [cardinalInterp_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [cardinalFn_one, mul_zero]

private lemma tendsto_finset_sum_real {α ι : Type*} (l : Filter α) (s : Finset ι)
    (g : ι → α → ℝ) (a : ι → ℝ) (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- Limiting grid-interpolation property `lim_{r → r_{q, j + 1}} S_q^N(r) = f(r_{q, j + 1})`
for every pseudospectral grid point `j : Fin N`. -/
theorem tendsto_cardinalInterp_grid (q N : ℕ) (f : ℝ → ℝ) (j : Fin N) :
    Tendsto (cardinalInterp q N f) (𝓝[≠] (dhtGridPoint q N j)) (𝓝 (f (dhtGridPoint q N j))) := by
  have hsum : Tendsto
      (fun r : ℝ ↦ ∑ i ∈ Finset.univ, f (dhtGridPoint q N i) * cardinalFn q N i r)
      (𝓝[≠] (dhtGridPoint q N j))
      (𝓝 (∑ i ∈ Finset.univ,
        f (dhtGridPoint q N i) * (if i = j then (1 : ℝ) else 0))) := by
    refine tendsto_finset_sum_real _ Finset.univ _ _ fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa using tendsto_const_nhds.mul (tendsto_cardinalFn_grid q N i)
    · simp only [hij, ↓reduceIte]
      have hcont : ContinuousAt (cardinalFn q N i) (dhtGridPoint q N j) := by
        rw [cardinalFn_def]
        have hkN : Real.besselJNatZero q (N + 1) ≠ 0 :=
          (Real.besselJNatZero_pos q (Nat.succ_pos _)).ne'
        have hmul : dhtGridPoint q N j * Real.besselJNatZero q (N + 1) =
            Real.besselJNatZero q (j.1 + 1) := by
          rw [dhtGridPoint_apply]
          exact div_mul_cancel₀ _ hkN
        have hne_k : Real.besselJNatZero q (i.1 + 1) ≠ Real.besselJNatZero q (j.1 + 1) := by
          refine (Real.strictMono_besselJNatZero q).injective.ne ?_
          intro hval
          exact hij (Fin.ext (by omega))
        have hpos_i : 0 < Real.besselJNatZero q (i.1 + 1) :=
          Real.besselJNatZero_pos q (Nat.succ_pos _)
        have hpos_j : 0 < Real.besselJNatZero q (j.1 + 1) :=
          Real.besselJNatZero_pos q (Nat.succ_pos _)
        have hden_ne : Real.besselJNatZero q (i.1 + 1) ^ 2 -
            (dhtGridPoint q N j * Real.besselJNatZero q (N + 1)) ^ 2 ≠ 0 := by
          rw [hmul]
          have hfac : Real.besselJNatZero q (i.1 + 1) ^ 2 -
              Real.besselJNatZero q (j.1 + 1) ^ 2 =
              (Real.besselJNatZero q (i.1 + 1) - Real.besselJNatZero q (j.1 + 1)) *
                (Real.besselJNatZero q (i.1 + 1) + Real.besselJNatZero q (j.1 + 1)) := by ring
          rw [hfac]
          exact mul_ne_zero (sub_ne_zero.mpr hne_k) (by linarith)
        have h1 : ContinuousAt
            (fun r : ℝ ↦ 2 * Real.besselJNatZero q (i.1 + 1) /
              (Real.besselJNatZero q (i.1 + 1) ^ 2 -
                (r * Real.besselJNatZero q (N + 1)) ^ 2))
            (dhtGridPoint q N j) :=
          continuousAt_const.div
            ((continuous_const.sub
              ((continuous_id.mul continuous_const).pow 2)).continuousAt)
            hden_ne
        have h2 : ContinuousAt
            (fun r : ℝ ↦ Real.besselJ (q : ℝ) (r * Real.besselJNatZero q (N + 1)) /
              Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (i.1 + 1)))
            (dhtGridPoint q N j) :=
          (((Real.continuous_besselJ_natCast q).comp
            (continuous_id.mul continuous_const)).continuousAt).div
            continuousAt_const
            (Real.besselJ_succ_besselJNatZero_ne_zero q (Nat.succ_pos _))
        exact h1.mul h2
      have hlim : Tendsto (cardinalFn q N i) (𝓝[≠] (dhtGridPoint q N j)) (𝓝 0) := by
        have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {dhtGridPoint q N j}ᶜ))
        rwa [cardinalFn_grid_ne q N (Ne.symm hij)] at h
      exact tendsto_const_nhds.mul hlim
  have hval : ∑ i ∈ Finset.univ,
      f (dhtGridPoint q N i) * (if i = j then (1 : ℝ) else 0) = f (dhtGridPoint q N j) := by
    have hterm : ∑ i ∈ Finset.univ,
        f (dhtGridPoint q N i) * (if i = j then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.univ, (if i = j then f (dhtGridPoint q N i) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hterm, Finset.sum_ite_eq']
    simp
  rwa [hval] at hsum

end Papers.arxiv_2210_09736

end
