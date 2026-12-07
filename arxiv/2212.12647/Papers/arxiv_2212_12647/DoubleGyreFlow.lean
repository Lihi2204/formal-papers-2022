module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai Ming Chau, Shingyu Leung, "Within-Cluster
   Variability Exponent for Identifying Coherent Structures in Dynamical Systems", arXiv:2212.12647
   (v1), https://arxiv.org/abs/2212.12647. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12647.FlowAndFTLE

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Double Gyre Velocity Field, Domain Invariance, and Smooth Flow (`arXiv:2212.12647`, Section 4.1)

Formalization of the periodically varying double-gyre dynamical system, its Hamiltonian stream
function, $C^\infty$ regularity, exact divergence-freeness, domain box invariance on
$[0, 2] \times [0, 1]$, and smooth global flow `doubleGyreFlow` (`doubleGyreSmoothField`) from
Chau–Leung (`arXiv:2212.12647v1`, Section 4.1):

1. **Parameters, stream function, and Hamiltonian velocity field**:
   `DoubleGyreParams`, `doubleGyreStdParams`, time-varying coefficients `doubleGyreA`,
   `doubleGyreB`, polynomial profile `doubleGyreG`, stream function `doubleGyreStream`, spatial
   derivative `doubleGyreDxG`, velocity field `doubleGyreField`, Hamiltonian identities
   (`hasDerivAt_doubleGyreStream_y`, `hasDerivAt_doubleGyreStream_x`), $C^\infty$ smoothness
   (`contDiff_doubleGyreField`), and exact divergence-freeness
   (`divergence_doubleGyreField_eq_zero`).
2. **Domain box $[0, 2] \times [0, 1]$, boundary tangency, smooth flow, and invariance**:
   `doubleGyreBox`, 1-Lipschitz box projection `doubleGyreClamp`, boundary tangency on all four
   edges (`doubleGyreField_zero_left`, `doubleGyreField_zero_right`, `doubleGyreField_zero_bottom`,
   `doubleGyreField_zero_top`), explicit spatial Lipschitz constant `doubleGyreBoxLipConst` on
   $[0, 2] \times [0, 1]$, auxiliary globally Lipschitz clamped extension `doubleGyreBoxField`,
   smooth $C^\infty$ compactly supported extension `doubleGyreSmoothField` agreeing identically with
   `doubleGyreField` on `closedBall 0 3 ⊇ doubleGyreBox`, smooth global flow `doubleGyreFlow`,
   global $C^\infty$ spatial differentiability (`contDiff_doubleGyreFlow`), automatic Cauchy–Green
   positive definiteness (`posDef_cauchyGreenTensor_doubleGyre`), box invariance
   (`doubleGyreFlow_mem_box`), exact unclamped ODE solving (`hasDerivAt_doubleGyreFlow`,
   `eq_doubleGyreFlow_of_mem_box`), stationary corners (`doubleGyreFlow_corner_eq`), and invariance
   of the $x = 1$ separatrix when `params.eps = 0` (`doubleGyreFlow_one_x_of_eps_zero`).

## Source correspondence

- `chaleu22_NonFormat.tex` (Section 4.1, lines 518–525):
  stream function $\psi(x, y, t) = A \sin(\pi g(x, t)) \sin(\pi y)$, standard parameters
  $A = 0.1$, $\omega = 2\pi / 10$, $\epsilon = 0.1$, and domain box $[0, 2] \times [0, 1]$.

## Formalization Notes

Because `doubleGyreField` is only locally Lipschitz on $\mathbb{R}^2$, `doubleGyreSmoothField`
multiplies it by a $C^\infty$ radial bump `doubleGyreBump` supported in `ball 0 4` and equal to
$1$ on `closedBall 0 3 ⊇ doubleGyreBox = [0, 2] × [0, 1]`. Its global flow `doubleGyreFlow` is
$C^\infty$ everywhere on $\mathbb{R}^2$ (including $\partial([0, 2] \times [0, 1])$) and agrees
identically with the auxiliary `doubleGyreBoxField` flow (`doubleGyreFlow_eq_boxFlow_of_mem_box`)
and solves the unclamped ODE on `doubleGyreBox`.
-/

public section

namespace Papers.arxiv_2212_12647

open Filter Function Metric Real Set Topology
open scoped ContDiff Matrix.Norms.Frobenius

/-! ### 1. Parameters, Stream Function, and Hamiltonian Velocity Field -/

section StreamAndField

/-- Parameter tuple `(A, \omega, \epsilon)` for the time-periodic double-gyre stream function
`\psi(x, y, t) = A \sin(\pi g(x, t)) \sin(\pi y)`. -/
@[ext]
structure DoubleGyreParams where
  /-- Overall velocity amplitude `A`. -/
  A : ℝ
  /-- Temporal forcing angular frequency `\omega`. -/
  omega : ℝ
  /-- Perturbation amplitude `\epsilon` controlling gyre oscillation. -/
  eps : ℝ

/-- Standard double-gyre benchmark parameter choice `A = 0.1`, `\omega = 2\pi / 10`,
`\epsilon = 0.1` (`chaleu22_NonFormat.tex`, line 524). -/
@[expose] noncomputable def doubleGyreStdParams : DoubleGyreParams :=
  ⟨0.1, 2 * Real.pi / 10, 0.1⟩

/-- Unfolding lemma for `doubleGyreStdParams`. -/
lemma doubleGyreStdParams_def :
    doubleGyreStdParams = ⟨0.1, 2 * Real.pi / 10, 0.1⟩ := rfl

/-- Time-dependent quadratic coefficient `a(t) = \epsilon \sin(\omega t)`. -/
@[expose] noncomputable def doubleGyreA (params : DoubleGyreParams) (t : ℝ) : ℝ :=
  params.eps * Real.sin (params.omega * t)

/-- Unfolding lemma for `doubleGyreA`. -/
lemma doubleGyreA_def (params : DoubleGyreParams) :
    doubleGyreA params = fun t ↦ params.eps * Real.sin (params.omega * t) := rfl

/-- Pointwise evaluation of `doubleGyreA`. -/
@[simp, grind =]
lemma doubleGyreA_apply (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreA params t = params.eps * Real.sin (params.omega * t) := rfl

/-- Time-dependent linear coefficient `b(t) = 1 - 2\epsilon \sin(\omega t)`. -/
@[expose] noncomputable def doubleGyreB (params : DoubleGyreParams) (t : ℝ) : ℝ :=
  1 - 2 * params.eps * Real.sin (params.omega * t)

/-- Unfolding lemma for `doubleGyreB`. -/
lemma doubleGyreB_def (params : DoubleGyreParams) :
    doubleGyreB params = fun t ↦ 1 - 2 * params.eps * Real.sin (params.omega * t) := rfl

/-- Pointwise evaluation of `doubleGyreB`. -/
@[simp, grind =]
lemma doubleGyreB_apply (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreB params t = 1 - 2 * params.eps * Real.sin (params.omega * t) := rfl

/-- Spatial distortion polynomial `g(x, t) = a(t) x^2 + b(t) x`. -/
@[expose] noncomputable def doubleGyreG (params : DoubleGyreParams) (t x : ℝ) : ℝ :=
  doubleGyreA params t * x ^ 2 + doubleGyreB params t * x

/-- Unfolding lemma for `doubleGyreG`. -/
lemma doubleGyreG_def (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreG params t = fun x ↦ doubleGyreA params t * x ^ 2 + doubleGyreB params t * x := rfl

/-- Pointwise evaluation of `doubleGyreG`. -/
@[simp, grind =]
lemma doubleGyreG_apply (params : DoubleGyreParams) (t x : ℝ) :
    doubleGyreG params t x = doubleGyreA params t * x ^ 2 + doubleGyreB params t * x := rfl

/-- Boundary identity `g(0, t) = 0`. -/
theorem doubleGyreG_zero (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreG params t 0 = 0 := by
  rw [doubleGyreG_apply params]
  simp

/-- Boundary identity `g(2, t) = 2`. -/
theorem doubleGyreG_two (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreG params t 2 = 2 := by
  simp only [doubleGyreG_apply, doubleGyreA_apply, doubleGyreB_apply]
  ring

/-- When `\epsilon = 0`, `g(x, t) = x` identically. -/
theorem doubleGyreG_of_eps_zero {params : DoubleGyreParams} (heps : params.eps = 0) (t x : ℝ) :
    doubleGyreG params t x = x := by
  simp [heps]

/-- Symmetry identity `g(1, t) = 1` when `\epsilon = 0`. -/
theorem doubleGyreG_one_of_eps_zero {params : DoubleGyreParams} (heps : params.eps = 0) (t : ℝ) :
    doubleGyreG params t 1 = 1 :=
  doubleGyreG_of_eps_zero heps t 1

/-- Double-gyre stream function `\psi(x, y, t) = A \sin(\pi g(x, t)) \sin(\pi y)`. -/
@[expose] noncomputable def doubleGyreStream (params : DoubleGyreParams) (t x y : ℝ) : ℝ :=
  params.A * Real.sin (Real.pi * doubleGyreG params t x) * Real.sin (Real.pi * y)

/-- Unfolding lemma for `doubleGyreStream`. -/
lemma doubleGyreStream_def (params : DoubleGyreParams) (t x y : ℝ) :
    doubleGyreStream params t x y =
      params.A * Real.sin (Real.pi * doubleGyreG params t x) * Real.sin (Real.pi * y) := rfl

/-- Pointwise evaluation of `doubleGyreStream`. -/
@[simp, grind =]
lemma doubleGyreStream_apply (params : DoubleGyreParams) (t x y : ℝ) :
    doubleGyreStream params t x y =
      params.A * Real.sin (Real.pi * doubleGyreG params t x) * Real.sin (Real.pi * y) := rfl

/-- Partial derivative `\partial_x g(x, t) = 2 a(t) x + b(t)`. -/
@[expose] noncomputable def doubleGyreDxG (params : DoubleGyreParams) (t x : ℝ) : ℝ :=
  2 * doubleGyreA params t * x + doubleGyreB params t

/-- Unfolding lemma for `doubleGyreDxG`. -/
lemma doubleGyreDxG_def (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreDxG params t = fun x ↦ 2 * doubleGyreA params t * x + doubleGyreB params t := rfl

/-- Pointwise evaluation of `doubleGyreDxG`. -/
@[simp, grind =]
lemma doubleGyreDxG_apply (params : DoubleGyreParams) (t x : ℝ) :
    doubleGyreDxG params t x = 2 * doubleGyreA params t * x + doubleGyreB params t := rfl

private lemma hasDerivAt_doubleGyreG (params : DoubleGyreParams) (t x : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreG params t r) (doubleGyreDxG params t x) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ doubleGyreA params t * r ^ 2)
      (doubleGyreA params t * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (doubleGyreA params t)
  have h2 : HasDerivAt (fun r : ℝ ↦ doubleGyreB params t * r) (doubleGyreB params t) x :=
    ((hasDerivAt_id' x).const_mul (doubleGyreB params t)).congr_deriv (mul_one _)
  refine (h1.add h2).congr_deriv ?_
  simp only [doubleGyreDxG_apply, Nat.add_one_sub_one, pow_one]
  ring

/-- Time-periodic double-gyre Hamiltonian velocity field
`\mathbf{u}(t, (x, y)) = (-\partial_y \psi, \partial_x \psi)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def doubleGyreField (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![-Real.pi * params.A * Real.sin (Real.pi * doubleGyreG params t (p 0)) *
        Real.cos (Real.pi * p 1),
      Real.pi * params.A * doubleGyreDxG params t (p 0) *
        Real.cos (Real.pi * doubleGyreG params t (p 0)) * Real.sin (Real.pi * p 1)]

/-- Unfolding lemma for `doubleGyreField`. -/
lemma doubleGyreField_def (params : DoubleGyreParams) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreField params t p =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-Real.pi * params.A * Real.sin (Real.pi * doubleGyreG params t (p 0)) *
            Real.cos (Real.pi * p 1),
          Real.pi * params.A * doubleGyreDxG params t (p 0) *
            Real.cos (Real.pi * doubleGyreG params t (p 0)) * Real.sin (Real.pi * p 1)] := rfl

/-- First velocity component `u_0 = -\partial_y \psi`. -/
@[simp, grind =]
lemma doubleGyreField_apply_zero (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreField params t p 0 =
      -Real.pi * params.A * Real.sin (Real.pi * doubleGyreG params t (p 0)) *
        Real.cos (Real.pi * p 1) := rfl

/-- Second velocity component `u_1 = \partial_x \psi`. -/
@[simp, grind =]
lemma doubleGyreField_apply_one (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreField params t p 1 =
      Real.pi * params.A * doubleGyreDxG params t (p 0) *
        Real.cos (Real.pi * doubleGyreG params t (p 0)) * Real.sin (Real.pi * p 1) := rfl

/-- Hamiltonian `y`-derivative relation `\partial_y \psi(x, y, t) = -u_0(t, (x, y))`. -/
theorem hasDerivAt_doubleGyreStream_y (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun y ↦ doubleGyreStream params t (p 0) y)
      (-doubleGyreField params t p 0) (p 1) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi (p 1) :=
    ((hasDerivAt_id' (p 1)).const_mul Real.pi).congr_deriv (mul_one _)
  have hmul := (hlin.sin).const_mul (params.A * Real.sin (Real.pi * doubleGyreG params t (p 0)))
  refine hmul.congr_deriv ?_
  rw [doubleGyreField_apply_zero]
  ring

/-- Hamiltonian `x`-derivative relation `\partial_x \psi(x, y, t) = u_1(t, (x, y))`. -/
theorem hasDerivAt_doubleGyreStream_x (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun x ↦ doubleGyreStream params t x (p 1))
      (doubleGyreField params t p 1) (p 0) := by
  have hg : HasDerivAt (fun x ↦ Real.pi * doubleGyreG params t x)
      (Real.pi * doubleGyreDxG params t (p 0)) (p 0) :=
    (hasDerivAt_doubleGyreG params t (p 0)).const_mul Real.pi
  have hmul := ((hg.sin).const_mul params.A).mul_const (Real.sin (Real.pi * p 1))
  refine hmul.congr_deriv ?_
  rw [doubleGyreField_apply_one]
  ring

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i p = p i := rfl

/-- Smoothness (`C^\infty`) of `(t, p) \mapsto \mathbf{u}(t, p)` on `ℝ × ℝ²`. -/
theorem contDiff_doubleGyreField (params : DoubleGyreParams) :
    ContDiff ℝ ∞ (uncurry (doubleGyreField params)) := by
  have hx : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) :=
    (coordCLM 0).contDiff.comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) :=
    (coordCLM 1).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ doubleGyreA params q.1) := by
    simp only [doubleGyreA_def]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  have hb : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ doubleGyreB params q.1) := by
    simp only [doubleGyreB_def]
    exact contDiff_const.sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))
  have hg : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      doubleGyreG params q.1 (q.2 0)) := by
    simp only [doubleGyreG_def]
    exact (ha.mul (hx.pow 2)).add (hb.mul hx)
  have hdxg : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      doubleGyreDxG params q.1 (q.2 0)) := by
    simp only [doubleGyreDxG_def]
    exact ((contDiff_const.mul ha).mul hx).add hb
  have hf0 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      doubleGyreField params q.1 q.2 0) := by
    simp only [doubleGyreField_apply_zero]
    exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hg))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul hy))
  have hf1 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      doubleGyreField params q.1 q.2 1) := by
    simp only [doubleGyreField_apply_one]
    exact ((contDiff_const.mul hdxg).mul
      (Real.contDiff_cos.comp (contDiff_const.mul hg))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hy))
  have hpi : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fun i : Fin 2 ↦ doubleGyreField params q.1 q.2 i) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact hf0; exact hf1]
  have hcomp : uncurry (doubleGyreField params) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          fun i : Fin 2 ↦ doubleGyreField params q.1 q.2 i) := by
    funext ⟨t, p⟩; ext i; simp [uncurry]
  rw [hcomp]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

private noncomputable def doubleGyreJac (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-Real.pi ^ 2 * params.A * doubleGyreDxG params t (p 0) *
          Real.cos (Real.pi * doubleGyreG params t (p 0)) * Real.cos (Real.pi * p 1),
        Real.pi ^ 2 * params.A * Real.sin (Real.pi * doubleGyreG params t (p 0)) *
          Real.sin (Real.pi * p 1)],
      ![Real.pi * params.A *
          (2 * doubleGyreA params t * Real.cos (Real.pi * doubleGyreG params t (p 0)) -
            Real.pi * doubleGyreDxG params t (p 0) ^ 2 *
              Real.sin (Real.pi * doubleGyreG params t (p 0))) *
          Real.sin (Real.pi * p 1),
        Real.pi ^ 2 * params.A * doubleGyreDxG params t (p 0) *
          Real.cos (Real.pi * doubleGyreG params t (p 0)) * Real.cos (Real.pi * p 1)]]

private lemma hasFDerivAt_doubleGyreField (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (doubleGyreField params t)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (doubleGyreJac params t p)) p := by
  let J := doubleGyreJac params t p
  have hx : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) (coordCLM 0) p :=
    (coordCLM 0).hasFDerivAt
  have hy : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) (coordCLM 1) p :=
    (coordCLM 1).hasFDerivAt
  have hpi_g : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Real.pi * doubleGyreG params t (q 0))
      ((Real.pi * doubleGyreDxG params t (p 0)) • coordCLM 0) p := by
    have hg : HasDerivAt (fun x ↦ Real.pi * doubleGyreG params t x)
        (Real.pi * doubleGyreDxG params t (p 0)) (p 0) :=
      (hasDerivAt_doubleGyreG params t (p 0)).const_mul Real.pi
    exact (hg.comp_hasFDerivAt p hx).congr_fderiv rfl
  have hsin_g : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (Real.pi * doubleGyreG params t (q 0)))
      ((Real.cos (Real.pi * doubleGyreG params t (p 0)) *
        (Real.pi * doubleGyreDxG params t (p 0))) • coordCLM 0) p :=
    hpi_g.sin.congr_fderiv (by ext v; simp [smul_smul, mul_comm])
  have hcos_g : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (Real.pi * doubleGyreG params t (q 0)))
      ((-Real.sin (Real.pi * doubleGyreG params t (p 0)) *
        (Real.pi * doubleGyreDxG params t (p 0))) • coordCLM 0) p :=
    hpi_g.cos.congr_fderiv (by ext v; simp [smul_smul])
  have hpi_y : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * q 1)
      (Real.pi • coordCLM 1) p := hy.const_mul Real.pi
  have hcos_y : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.pi * q 1))
      ((-Real.sin (Real.pi * p 1) * Real.pi) • coordCLM 1) p :=
    hpi_y.cos.congr_fderiv (by ext v; simp [smul_smul])
  have hsin_y : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * q 1))
      ((Real.cos (Real.pi * p 1) * Real.pi) • coordCLM 1) p :=
    hpi_y.sin.congr_fderiv (by ext v; simp [smul_smul, mul_comm])
  have hdxg : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreDxG params t (q 0))
      ((2 * doubleGyreA params t) • coordCLM 0) p := by
    simpa only [doubleGyreDxG_def] using
      (hx.const_mul (2 * doubleGyreA params t)).add_const (doubleGyreB params t)
  have hf0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreField params t q 0)
      (J 0 0 • coordCLM 0 + J 0 1 • coordCLM 1) p := by
    refine ((hsin_g.const_mul (-Real.pi * params.A)).mul hcos_y).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      J, doubleGyreJac, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hf1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreField params t q 1)
      (J 1 0 • coordCLM 0 + J 1 1 • coordCLM 1) p := by
    refine (((hdxg.const_mul (Real.pi * params.A)).mul hcos_g).mul hsin_y).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      Pi.mul_apply, J, doubleGyreJac, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpi : HasFDerivAt (fun q ↦ fun i : Fin 2 ↦ doubleGyreField params t q i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ J i 0 • coordCLM 0 + J i 1 • coordCLM 1) p :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hf0; exact hf1]
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
    hpi).congr_fderiv ?_
  ext v i; dsimp only [J]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordCLM_apply]

/-- Exact divergence-freeness of the double-gyre velocity field:
`\mathrm{div}\,\mathbf{u}(t, p) = \mathrm{tr}(\nabla_p \mathbf{u}(t, p)) = 0` everywhere. -/
theorem divergence_doubleGyreField_eq_zero (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (Matrix.deformationMatrix (doubleGyreField params t) p) = 0 := by
  rw [Matrix.deformationMatrix_eq_of_hasFDerivAt (hasFDerivAt_doubleGyreField params t p),
    Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, doubleGyreJac, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

end StreamAndField

/-! ### 2. Domain Box $[0, 2] \times [0, 1]$, Boundary Tangency, Smooth Flow, and Invariance -/

section BoxAndFlow

/-- Computational domain box `[0, 2] \times [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def doubleGyreBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 ∈ Icc (0 : ℝ) 1}

/-- Unfolding lemma for `doubleGyreBox`. -/
lemma doubleGyreBox_def :
    doubleGyreBox = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 ∈ Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `doubleGyreBox`. -/
@[simp, grind =]
lemma mem_doubleGyreBox_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ doubleGyreBox ↔ p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Convexity of the domain box `[0, 2] \times [0, 1]`. -/
theorem convex_doubleGyreBox : Convex ℝ doubleGyreBox := by
  intro p hp q hq a b ha hb hab
  rw [mem_doubleGyreBox_iff] at hp hq ⊢
  exact ⟨convex_Icc (0 : ℝ) 2 hp.1 hq.1 ha hb hab,
    convex_Icc (0 : ℝ) 1 hp.2 hq.2 ha hb hab⟩

/-- Coordinatewise projection onto `[0, 2] \times [0, 1]`. -/
@[expose]
noncomputable def doubleGyreClamp (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(projIcc (0 : ℝ) 2 (by norm_num) (p 0) : ℝ),
      (projIcc (0 : ℝ) 1 (by norm_num) (p 1) : ℝ)]

/-- Unfolding lemma for `doubleGyreClamp`. -/
lemma doubleGyreClamp_def (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreClamp p = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(projIcc (0 : ℝ) 2 (by norm_num) (p 0) : ℝ),
        (projIcc (0 : ℝ) 1 (by norm_num) (p 1) : ℝ)] := rfl

/-- First coordinate of `doubleGyreClamp`. -/
@[simp, grind =]
lemma doubleGyreClamp_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreClamp p 0 = projIcc (0 : ℝ) 2 (by norm_num) (p 0) := rfl

/-- Second coordinate of `doubleGyreClamp`. -/
@[simp, grind =]
lemma doubleGyreClamp_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreClamp p 1 = projIcc (0 : ℝ) 1 (by norm_num) (p 1) := rfl

/-- `doubleGyreClamp p` always belongs to `doubleGyreBox`. -/
theorem doubleGyreClamp_mem_box (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreClamp p ∈ doubleGyreBox := by
  rw [mem_doubleGyreBox_iff, doubleGyreClamp_apply_zero, doubleGyreClamp_apply_one]
  exact ⟨(projIcc (0 : ℝ) 2 (by norm_num) (p 0)).2,
    (projIcc (0 : ℝ) 1 (by norm_num) (p 1)).2⟩

/-- `doubleGyreClamp` acts as the identity on `doubleGyreBox`. -/
theorem doubleGyreClamp_eq_self_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ doubleGyreBox) :
    doubleGyreClamp p = p := by
  rw [mem_doubleGyreBox_iff] at hp
  ext i
  fin_cases i
  · simp [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) hp.1]
  · simp [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hp.2]

private lemma abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(projIcc a b hab x : ℝ) - (projIcc a b hab y : ℝ)| ≤ |x - y| := by
  have hmin : ∀ u v : ℝ, |min b u - min b v| ≤ |u - v| := fun u v ↦ by
    rw [abs_le]
    have h2 : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
    have h3 : v ≤ u + |u - v| := by linarith [neg_le_abs (u - v)]
    have ha1 : min b v - |u - v| ≤ min b u :=
      le_min (by linarith [min_le_left b v, abs_nonneg (u - v)]) (by linarith [min_le_right b v])
    have ha2 : min b u - |u - v| ≤ min b v :=
      le_min (by linarith [min_le_left b u, abs_nonneg (u - v)]) (by linarith [min_le_right b u])
    exact ⟨by linarith, by linarith⟩
  have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := fun u v ↦ by
    rw [abs_le]
    have h2 : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
    have h3 : v ≤ u + |u - v| := by linarith [neg_le_abs (u - v)]
    have hb1 : max a u ≤ max a v + |u - v| :=
      max_le (by linarith [le_max_left a v, abs_nonneg (u - v)]) (by linarith [le_max_right a v])
    have hb2 : max a v ≤ max a u + |u - v| :=
      max_le (by linarith [le_max_left a u, abs_nonneg (u - v)]) (by linarith [le_max_right a u])
    exact ⟨by linarith, by linarith⟩
  rw [coe_projIcc, coe_projIcc]
  exact (hmax _ _).trans (hmin x y)

/-- `doubleGyreClamp` is 1-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_doubleGyreClamp : LipschitzWith 1 doubleGyreClamp := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖doubleGyreClamp p - doubleGyreClamp q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, doubleGyreClamp_apply_zero,
      doubleGyreClamp_apply_one]
    have h0 : |(projIcc (0 : ℝ) 2 (by norm_num) (p 0) : ℝ) -
        (projIcc (0 : ℝ) 2 (by norm_num) (q 0) : ℝ)| ^ 2 ≤ |p 0 - q 0| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_projIcc_sub_le (by norm_num) (p 0) (q 0)) 2
    have h1 : |(projIcc (0 : ℝ) 1 (by norm_num) (p 1) : ℝ) -
        (projIcc (0 : ℝ) 1 (by norm_num) (q 1) : ℝ)| ^ 2 ≤ |p 1 - q 1| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_projIcc_sub_le (by norm_num) (p 1) (q 1)) 2
    rw [sq_abs, sq_abs] at h0 h1
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Non-expansiveness inequality `‖doubleGyreClamp p - doubleGyreClamp q‖ ≤ ‖p - q‖`. -/
theorem norm_doubleGyreClamp_sub_le (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖doubleGyreClamp p - doubleGyreClamp q‖ ≤ ‖p - q‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    lipschitzWith_doubleGyreClamp.dist_le_mul p q

/-- Boundary tangency on the left edge `x = 0`: `u_0 = 0`. -/
theorem doubleGyreField_zero_left (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 = 0) :
    doubleGyreField params t p 0 = 0 := by
  rw [doubleGyreField_apply_zero params, hp, doubleGyreG_zero params]
  simp

/-- Boundary tangency on the right edge `x = 2`: `u_0 = 0`. -/
theorem doubleGyreField_zero_right (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 = 2) :
    doubleGyreField params t p 0 = 0 := by
  rw [doubleGyreField_apply_zero params, hp, doubleGyreG_two params,
    show Real.pi * 2 = 2 * Real.pi by ring, Real.sin_two_mul]
  simp

/-- Boundary tangency on the bottom edge `y = 0`: `u_1 = 0`. -/
theorem doubleGyreField_zero_bottom (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 = 0) :
    doubleGyreField params t p 1 = 0 := by
  rw [doubleGyreField_apply_one params, hp]
  simp

/-- Boundary tangency on the top edge `y = 1`: `u_1 = 0`. -/
theorem doubleGyreField_zero_top (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 = 1) :
    doubleGyreField params t p 1 = 0 := by
  rw [doubleGyreField_apply_one params, hp]
  simp

/-- Explicit spatial Lipschitz constant for `doubleGyreField params t` on `[0, 2] \times [0, 1]`. -/
@[expose] noncomputable def doubleGyreBoxLipConst (params : DoubleGyreParams) : ℝ :=
  Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) +
    Real.pi ^ 2 * |params.A| +
    Real.pi * |params.A| * (2 * |params.eps| + Real.pi * (1 + 2 * |params.eps|) ^ 2) +
    Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|)

/-- Unfolding lemma for `doubleGyreBoxLipConst`. -/
lemma doubleGyreBoxLipConst_def (params : DoubleGyreParams) :
    doubleGyreBoxLipConst params =
      Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) +
        Real.pi ^ 2 * |params.A| +
        Real.pi * |params.A| * (2 * |params.eps| + Real.pi * (1 + 2 * |params.eps|) ^ 2) +
        Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) := rfl

/-- Nonnegativity of `doubleGyreBoxLipConst`. -/
theorem doubleGyreBoxLipConst_nonneg (params : DoubleGyreParams) :
    0 ≤ doubleGyreBoxLipConst params := by
  rw [doubleGyreBoxLipConst_def params]
  positivity

private lemma abs_doubleGyreA_le (params : DoubleGyreParams) (t : ℝ) :
    |doubleGyreA params t| ≤ |params.eps| := by
  rw [doubleGyreA_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma abs_doubleGyreDxG_le (params : DoubleGyreParams) (t : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 2) :
    |doubleGyreDxG params t x| ≤ 1 + 2 * |params.eps| := by
  have heq : doubleGyreDxG params t x = 1 + 2 * doubleGyreA params t * (x - 1) := by
    simp only [doubleGyreDxG_apply, doubleGyreA_apply, doubleGyreB_apply]
    ring
  have hx1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc |doubleGyreDxG params t x|
      = |1 + 2 * doubleGyreA params t * (x - 1)| := by rw [heq]
    _ ≤ |1| + |2 * doubleGyreA params t * (x - 1)| := abs_add_le _ _
    _ = 1 + 2 * |doubleGyreA params t| * |x - 1| := by simp [abs_mul]
    _ ≤ 1 + 2 * |params.eps| * 1 := by
        have hA := abs_doubleGyreA_le params t
        gcongr
    _ = 1 + 2 * |params.eps| := by ring

private lemma norm_fin2_le_abs_add_abs (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (v 0), sq_abs (v 1), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma frobenius_norm_fin2_le_sum_abs (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ≤ |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by
  have hsq : ‖M‖ ^ 2 ≤ (|M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq M, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : M 0 0 * M 0 0 = |M 0 0| ^ 2 := by rw [← sq, sq_abs]
    have h01 : M 0 1 * M 0 1 = |M 0 1| ^ 2 := by rw [← sq, sq_abs]
    have h10 : M 1 0 * M 1 0 = |M 1 0| ^ 2 := by rw [← sq, sq_abs]
    have h11 : M 1 1 * M 1 1 = |M 1 1| ^ 2 := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg (M 0 0), abs_nonneg (M 0 1), abs_nonneg (M 1 0), abs_nonneg (M 1 1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma norm_jac_doubleGyreField_le_of_dxg_le (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) {C_dxg : ℝ} (hC : 0 ≤ C_dxg)
    (hdxg : |doubleGyreDxG params t (p 0)| ≤ C_dxg) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (doubleGyreJac params t p)‖ ≤
      Real.pi ^ 2 * |params.A| * C_dxg + Real.pi ^ 2 * |params.A| +
        Real.pi * |params.A| * (2 * |params.eps| + Real.pi * C_dxg ^ 2) +
        Real.pi ^ 2 * |params.A| * C_dxg := by
  refine (Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm _).trans
    ((frobenius_norm_fin2_le_sum_abs _).trans ?_)
  set J := doubleGyreJac params t p
  have ha := abs_doubleGyreA_le params t
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hcos_g := Real.abs_cos_le_one (Real.pi * doubleGyreG params t (p 0))
  have hsin_g := Real.abs_sin_le_one (Real.pi * doubleGyreG params t (p 0))
  have hcos_y := Real.abs_cos_le_one (Real.pi * p 1)
  have hsin_y := Real.abs_sin_le_one (Real.pi * p 1)
  have h00 : |J 0 0| ≤ Real.pi ^ 2 * |params.A| * C_dxg := by
    change |-Real.pi ^ 2 * params.A * doubleGyreDxG params t (p 0) *
      Real.cos (Real.pi * doubleGyreG params t (p 0)) * Real.cos (Real.pi * p 1)| ≤ _
    simp only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi)]
    calc Real.pi ^ 2 * |params.A| * |doubleGyreDxG params t (p 0)| *
          |Real.cos (Real.pi * doubleGyreG params t (p 0))| * |Real.cos (Real.pi * p 1)|
        ≤ Real.pi ^ 2 * |params.A| * C_dxg * 1 * 1 := by gcongr
      _ = Real.pi ^ 2 * |params.A| * C_dxg := by ring
  have h01 : |J 0 1| ≤ Real.pi ^ 2 * |params.A| := by
    change |Real.pi ^ 2 * params.A * Real.sin (Real.pi * doubleGyreG params t (p 0)) *
      Real.sin (Real.pi * p 1)| ≤ _
    simp only [abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
    calc Real.pi ^ 2 * |params.A| *
          |Real.sin (Real.pi * doubleGyreG params t (p 0))| * |Real.sin (Real.pi * p 1)|
        ≤ Real.pi ^ 2 * |params.A| * 1 * 1 := by gcongr
      _ = Real.pi ^ 2 * |params.A| := by ring
  have h10 : |J 1 0| ≤
      Real.pi * |params.A| * (2 * |params.eps| + Real.pi * C_dxg ^ 2) := by
    change |Real.pi * params.A *
      (2 * doubleGyreA params t * Real.cos (Real.pi * doubleGyreG params t (p 0)) -
        Real.pi * doubleGyreDxG params t (p 0) ^ 2 *
          Real.sin (Real.pi * doubleGyreG params t (p 0))) *
      Real.sin (Real.pi * p 1)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpi]
    have hmid : |2 * doubleGyreA params t * Real.cos (Real.pi * doubleGyreG params t (p 0)) -
        Real.pi * doubleGyreDxG params t (p 0) ^ 2 *
          Real.sin (Real.pi * doubleGyreG params t (p 0))| ≤
        2 * |params.eps| + Real.pi * C_dxg ^ 2 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |doubleGyreA params t| * |Real.cos (Real.pi * doubleGyreG params t (p 0))|
            ≤ 2 * |params.eps| * 1 := by gcongr
          _ = 2 * |params.eps| := mul_one _
      · rw [abs_mul, abs_mul, abs_of_nonneg hpi, abs_pow]
        calc Real.pi * |doubleGyreDxG params t (p 0)| ^ 2 *
              |Real.sin (Real.pi * doubleGyreG params t (p 0))|
            ≤ Real.pi * C_dxg ^ 2 * 1 := by gcongr
          _ = Real.pi * C_dxg ^ 2 := mul_one _
    calc Real.pi * |params.A| *
          |2 * doubleGyreA params t * Real.cos (Real.pi * doubleGyreG params t (p 0)) -
            Real.pi * doubleGyreDxG params t (p 0) ^ 2 *
              Real.sin (Real.pi * doubleGyreG params t (p 0))| *
          |Real.sin (Real.pi * p 1)|
        ≤ Real.pi * |params.A| * (2 * |params.eps| + Real.pi * C_dxg ^ 2) * 1 := by gcongr
      _ = Real.pi * |params.A| * (2 * |params.eps| + Real.pi * C_dxg ^ 2) := by ring
  have h11 : |J 1 1| ≤ Real.pi ^ 2 * |params.A| * C_dxg := by
    change |Real.pi ^ 2 * params.A * doubleGyreDxG params t (p 0) *
      Real.cos (Real.pi * doubleGyreG params t (p 0)) * Real.cos (Real.pi * p 1)| ≤ _
    simp only [abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
    calc Real.pi ^ 2 * |params.A| * |doubleGyreDxG params t (p 0)| *
          |Real.cos (Real.pi * doubleGyreG params t (p 0))| * |Real.cos (Real.pi * p 1)|
        ≤ Real.pi ^ 2 * |params.A| * C_dxg * 1 * 1 := by gcongr
      _ = Real.pi ^ 2 * |params.A| * C_dxg := by ring
  linarith

/-- Spatial Fréchet derivative norm bound on `[0, 2] \times [0, 1]`. -/
theorem norm_fderiv_doubleGyreField_le (params : DoubleGyreParams) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ doubleGyreBox) :
    ‖fderiv ℝ (doubleGyreField params t) z‖ ≤ doubleGyreBoxLipConst params := by
  rw [mem_doubleGyreBox_iff] at hz
  rw [(hasFDerivAt_doubleGyreField params t z).fderiv, doubleGyreBoxLipConst_def]
  exact norm_jac_doubleGyreField_le_of_dxg_le params t z (by positivity)
    (abs_doubleGyreDxG_le params t hz.1)

/-- Spatial Lipschitz continuity of `doubleGyreField params t` on `doubleGyreBox`. -/
theorem doubleGyreField_lipschitzOn_box (params : DoubleGyreParams) (t : ℝ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ doubleGyreBox) (hq : q ∈ doubleGyreBox) :
    ‖doubleGyreField params t p - doubleGyreField params t q‖ ≤
      doubleGyreBoxLipConst params * ‖p - q‖ :=
  convex_doubleGyreBox.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_doubleGyreField params t z).differentiableAt)
    (fun _ hz ↦ norm_fderiv_doubleGyreField_le params t hz) hq hp

/-- Box-clamped globally Lipschitz extension of `doubleGyreField` to `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def doubleGyreBoxField (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  doubleGyreField params t (doubleGyreClamp p)

/-- Unfolding lemma for `doubleGyreBoxField`. -/
lemma doubleGyreBoxField_def (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreBoxField params t p = doubleGyreField params t (doubleGyreClamp p) := rfl

/-- Pointwise evaluation of `doubleGyreBoxField`. -/
@[simp, grind =]
lemma doubleGyreBoxField_apply (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreBoxField params t p = doubleGyreField params t (doubleGyreClamp p) := rfl

/-- On `doubleGyreBox`, `doubleGyreBoxField` agrees identically with `doubleGyreField`. -/
theorem doubleGyreBoxField_eq_of_mem_box (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ doubleGyreBox) :
    doubleGyreBoxField params t p = doubleGyreField params t p := by
  rw [doubleGyreBoxField_apply params, doubleGyreClamp_eq_self_of_mem hp]

/-- Joint continuity of `(t, p) \mapsto doubleGyreBoxField params t p` on `ℝ × ℝ²`. -/
theorem continuous_doubleGyreBoxField (params : DoubleGyreParams) :
    Continuous (uncurry (doubleGyreBoxField params)) := by
  have hcomp : uncurry (doubleGyreBoxField params) =
      fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        uncurry (doubleGyreField params) (q.1, doubleGyreClamp q.2) := rfl
  rw [hcomp]
  exact (contDiff_doubleGyreField params).continuous.comp
    (continuous_fst.prodMk (lipschitzWith_doubleGyreClamp.continuous.comp continuous_snd))

/-- Global spatial Lipschitz continuity of `doubleGyreBoxField params t` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitz_doubleGyreBoxField (params : DoubleGyreParams) (t : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖doubleGyreBoxField params t p - doubleGyreBoxField params t q‖ ≤
      doubleGyreBoxLipConst params * ‖p - q‖ := by
  rw [doubleGyreBoxField_apply, doubleGyreBoxField_apply]
  refine (doubleGyreField_lipschitzOn_box params t (doubleGyreClamp_mem_box p)
    (doubleGyreClamp_mem_box q)).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_doubleGyreClamp_sub_le p q)
    (doubleGyreBoxLipConst_nonneg params)

private noncomputable def doubleGyreBump :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨3, 4, by norm_num, by norm_num⟩

/-- Smooth compactly supported extension of `doubleGyreField` agreeing identically with
`doubleGyreField` on `closedBall 0 3` (an open neighborhood of `doubleGyreBox = [0, 2] × [0, 1]`).
-/
noncomputable def doubleGyreSmoothField (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  doubleGyreBump p • doubleGyreField params t p

private lemma doubleGyreSmoothField_apply (params : DoubleGyreParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreSmoothField params t p = doubleGyreBump p • doubleGyreField params t p := rfl

/-- Every point `p ∈ doubleGyreBox` (`[0, 2] × [0, 1]`) lies inside the open ball `ball 0 3`. -/
theorem mem_ball_three_of_mem_doubleGyreBox {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ doubleGyreBox) :
    p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
  rw [mem_doubleGyreBox_iff] at hp
  rw [mem_ball_zero_iff]
  have hsq : ‖p‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  nlinarith [norm_nonneg p]

/-- On `closedBall 0 3`, `doubleGyreSmoothField` equals the unclamped `doubleGyreField`. -/
theorem doubleGyreSmoothField_eq_of_norm_le (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 3) :
    doubleGyreSmoothField params t p = doubleGyreField params t p := by
  have hp_mem : p ∈ Metric.closedBall 0 doubleGyreBump.rIn := by
    rw [mem_closedBall_zero_iff, show doubleGyreBump.rIn = 3 from rfl]
    exact hp
  rw [doubleGyreSmoothField_apply params t p, doubleGyreBump.one_of_mem_closedBall hp_mem,
    one_smul]

/-- On `doubleGyreBox`, `doubleGyreSmoothField` agrees identically with `doubleGyreField`. -/
theorem doubleGyreSmoothField_eq_of_mem_box (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ doubleGyreBox) :
    doubleGyreSmoothField params t p = doubleGyreField params t p :=
  doubleGyreSmoothField_eq_of_norm_le params t
    (le_of_lt (mem_ball_zero_iff.mp (mem_ball_three_of_mem_doubleGyreBox hp)))

/-- Joint `C^∞` smoothness of `(t, p) ↦ doubleGyreSmoothField params t p` on `ℝ × ℝ²`. -/
theorem contDiff_doubleGyreSmoothField (params : DoubleGyreParams) :
    ContDiff ℝ ∞ (uncurry (doubleGyreSmoothField params)) := by
  have hcomp : uncurry (doubleGyreSmoothField params) =
      fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        doubleGyreBump q.2 • uncurry (doubleGyreField params) q := by
    funext ⟨t, p⟩; rfl
  rw [hcomp]
  exact (doubleGyreBump.contDiff.comp contDiff_snd).smul (contDiff_doubleGyreField params)

private lemma abs_doubleGyreDxG_le_ball4 (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 4) :
    |doubleGyreDxG params t (p 0)| ≤ 1 + 10 * |params.eps| := by
  have hp0 : |p 0| ≤ 4 :=
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le p 0).trans hp)
  have ha := abs_doubleGyreA_le params t
  have hb : |doubleGyreB params t| ≤ 1 + 2 * |params.eps| := by
    rw [doubleGyreB_apply]
    have h2 : |2 * params.eps * Real.sin (params.omega * t)| ≤ 2 * |params.eps| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |params.eps| * |Real.sin (params.omega * t)| ≤ 2 * |params.eps| * 1 := by
            gcongr; exact Real.abs_sin_le_one _
        _ = 2 * |params.eps| := mul_one _
    exact (abs_sub _ _).trans (by linarith [show |(1 : ℝ)| = 1 from abs_one])
  rw [doubleGyreDxG_apply]
  have h1 : |2 * doubleGyreA params t * p 0| ≤ 8 * |params.eps| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |doubleGyreA params t| * |p 0| ≤ 2 * |params.eps| * 4 := by gcongr
      _ = 8 * |params.eps| := by ring
  exact (abs_add_le _ _).trans (by linarith)

private lemma norm_doubleGyreField_le_ball4 (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 4) :
    ‖doubleGyreField params t p‖ ≤
      Real.pi * |params.A| + Real.pi * |params.A| * (1 + 10 * |params.eps|) := by
  have hdxg := abs_doubleGyreDxG_le_ball4 params t hp
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hsin_g := Real.abs_sin_le_one (Real.pi * doubleGyreG params t (p 0))
  have hcos_g := Real.abs_cos_le_one (Real.pi * doubleGyreG params t (p 0))
  have hcos_y := Real.abs_cos_le_one (Real.pi * p 1)
  have hsin_y := Real.abs_sin_le_one (Real.pi * p 1)
  refine (norm_fin2_le_abs_add_abs _).trans (add_le_add ?_ ?_)
  · rw [doubleGyreField_apply_zero, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hpi]
    calc Real.pi * |params.A| * |Real.sin (Real.pi * doubleGyreG params t (p 0))| *
          |Real.cos (Real.pi * p 1)| ≤ Real.pi * |params.A| * 1 * 1 := by gcongr
      _ = Real.pi * |params.A| := by ring
  · rw [doubleGyreField_apply_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpi]
    calc Real.pi * |params.A| * |doubleGyreDxG params t (p 0)| *
          |Real.cos (Real.pi * doubleGyreG params t (p 0))| * |Real.sin (Real.pi * p 1)|
        ≤ Real.pi * |params.A| * (1 + 10 * |params.eps|) * 1 * 1 := by gcongr
      _ = Real.pi * |params.A| * (1 + 10 * |params.eps|) := by ring

/-- Uniform global spatial Lipschitz existence for `doubleGyreSmoothField`. -/
theorem exists_lipschitz_doubleGyreSmoothField (params : DoubleGyreParams) :
    ∃ K ≥ 0, ∀ t p q,
      ‖doubleGyreSmoothField params t p - doubleGyreSmoothField params t q‖ ≤ K * ‖p - q‖ := by
  have hcont_fd : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖fderiv ℝ doubleGyreBump p‖) :=
    ((doubleGyreBump.contDiff (n := 1)).continuous_fderiv (by simp)).norm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).bddAbove_image
    hcont_fd.continuousOn
  set C_χ : ℝ := max C₀ 0
  set M_u : ℝ := Real.pi * |params.A| + Real.pi * |params.A| * (1 + 10 * |params.eps|)
  set M_J : ℝ :=
    Real.pi ^ 2 * |params.A| * (1 + 10 * |params.eps|) + Real.pi ^ 2 * |params.A| +
      Real.pi * |params.A| * (2 * |params.eps| + Real.pi * (1 + 10 * |params.eps|) ^ 2) +
      Real.pi ^ 2 * |params.A| * (1 + 10 * |params.eps|)
  have hC_χ : 0 ≤ C_χ := le_max_right _ _
  have hM_u : 0 ≤ M_u := by positivity
  refine ⟨M_J + C_χ * M_u, by positivity, fun t p q ↦ ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦
    ((doubleGyreBump.contDiff (n := 1)).differentiable (by simp) z).smul
      (hasFDerivAt_doubleGyreField params t z).differentiableAt) (fun z _ ↦ ?_) trivial trivial
  by_cases hz : ‖z‖ ≤ 4
  · have hfd_bump : ‖fderiv ℝ doubleGyreBump z‖ ≤ C_χ :=
      (hC₀ ⟨z, by simpa [mem_closedBall_zero_iff] using hz, rfl⟩).trans (le_max_left _ 0)
    have hfd_smul : HasFDerivAt (doubleGyreSmoothField params t)
        (doubleGyreBump z • Matrix.toEuclideanCLM (𝕜 := ℝ) (doubleGyreJac params t z) +
          (fderiv ℝ doubleGyreBump z).smulRight (doubleGyreField params t z)) z :=
      ((doubleGyreBump.contDiff (n := 1)).differentiable (by simp) z).hasFDerivAt.smul
        (hasFDerivAt_doubleGyreField params t z)
    rw [hfd_smul.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg doubleGyreBump.nonneg]
      calc doubleGyreBump z * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (doubleGyreJac params t z)‖
          ≤ 1 * M_J := mul_le_mul doubleGyreBump.le_one
            (norm_jac_doubleGyreField_le_of_dxg_le params t z (by positivity)
              (abs_doubleGyreDxG_le_ball4 params t hz)) (norm_nonneg _) zero_le_one
        _ = M_J := one_mul _
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖(fderiv ℝ doubleGyreBump z) w‖ * ‖doubleGyreField params t z‖
          ≤ (‖fderiv ℝ doubleGyreBump z‖ * ‖w‖) * M_u := mul_le_mul
            (ContinuousLinearMap.le_opNorm _ _)
            (norm_doubleGyreField_le_ball4 params t hz) (norm_nonneg _) (by positivity)
        _ ≤ (C_χ * ‖w‖) * M_u := by gcongr
        _ = C_χ * M_u * ‖w‖ := by ring
  · push Not at hz
    have hev : doubleGyreSmoothField params t =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        fun w hw ↦ by
          have h0 : doubleGyreBump w = 0 := by
            by_contra hne
            have hmem : w ∈ Function.support doubleGyreBump := hne
            rw [doubleGyreBump.support_eq, mem_ball_zero_iff,
              (show doubleGyreBump.rOut = 4 from rfl)] at hmem
            linarith
          simp [doubleGyreSmoothField_apply, h0]
    rw [hev.fderiv_eq]
    simp only [fderiv_const_apply, norm_zero]
    positivity

/-- Global-in-time flow map `\Phi_s^t(p_0)` of the smooth double-gyre extension
`doubleGyreSmoothField`, agreeing identically with the unclamped double-gyre flow on
`doubleGyreBox = [0, 2] × [0, 1]`. -/
@[expose] noncomputable def doubleGyreFlow (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  flowMapGlobal (doubleGyreSmoothField params) s p₀ t

/-- Unfolding lemma for `doubleGyreFlow`. -/
lemma doubleGyreFlow_def (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreFlow params s p₀ t = flowMapGlobal (doubleGyreSmoothField params) s p₀ t := rfl

/-- Pointwise evaluation of `doubleGyreFlow`. -/
@[simp, grind =]
lemma doubleGyreFlow_apply (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreFlow params s p₀ t = flowMapGlobal (doubleGyreSmoothField params) s p₀ t := rfl

/-- Initial condition `doubleGyreFlow params s p₀ s = p₀`. -/
theorem doubleGyreFlow_init (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlow params s p₀ s = p₀ := by
  rw [doubleGyreFlow_apply params, flowMapGlobal_init]

/-- Flow cocycle composition law for `doubleGyreFlow`. -/
theorem doubleGyreFlow_comp (params : DoubleGyreParams) (t₀ s t : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlow params s (doubleGyreFlow params t₀ p₀ s) t =
      doubleGyreFlow params t₀ p₀ t := by
  obtain ⟨_, _, hlip⟩ := exists_lipschitz_doubleGyreSmoothField params
  rw [doubleGyreFlow_apply, doubleGyreFlow_apply, doubleGyreFlow_apply]
  exact flowMapGlobal_comp (contDiff_doubleGyreSmoothField params).continuous hlip t₀ s t p₀

/-- Global `C^∞` spatial dependence of `p ↦ doubleGyreFlow params t₀ p t` on all of `ℝ²`
(including boundary points of `[0, 2] × [0, 1]`). -/
theorem contDiff_doubleGyreFlow (params : DoubleGyreParams) (t₀ t : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreFlow params t₀ p t) := by
  obtain ⟨_, _, hlip⟩ := exists_lipschitz_doubleGyreSmoothField params
  have hu_cd := contDiff_doubleGyreSmoothField params
  have hsmooth : ∀ τ : ℝ, ContDiff ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (doubleGyreSmoothField params τ) :=
    fun τ ↦ by
      have hcomp : ContDiff ℝ ∞ (doubleGyreSmoothField params τ) := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          hu_cd.comp (contDiff_const.prodMk contDiff_id)
      simpa only [top_add] using hcomp
  have hiter : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) + 1 →
      Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedFDeriv ℝ k (doubleGyreSmoothField params q.1) q.2) := fun k _ ↦
    hu_cd.continuous_iteratedFDeriv_prod_right k (by simp)
  simpa using contDiff_flowMapGlobal (n := (⊤ : ℕ∞)) hsmooth hiter hlip t₀ t

/-- Automatic invertibility of the spatial deformation matrix of `doubleGyreFlow` at every
`x ∈ ℝ²` (including all corners and boundary points of `doubleGyreBox`). -/
theorem isUnit_flowDeformationMatrix_doubleGyre (params : DoubleGyreParams) {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (x : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (flowDeformationMatrix (doubleGyreSmoothField params) a b t₀ t x) := by
  obtain ⟨_, _, hlip⟩ := exists_lipschitz_doubleGyreSmoothField params
  have hu_cd := contDiff_doubleGyreSmoothField params
  have hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (doubleGyreSmoothField params τ) := fun τ _ ↦
    (hu_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (doubleGyreSmoothField params p.1) p.2)
      (Icc a b ×ˢ univ) := by
    have hc := hu_cd.continuous_iteratedFDeriv_prod_right 1 (by simp)
    have hcomp : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (doubleGyreSmoothField params p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))) ∘
          fun p ↦ iteratedFDeriv ℝ 1 (doubleGyreSmoothField params p.1) p.2 := by
      ext p v
      simp [continuousMultilinearCurryFin1_apply]
    rw [hcomp]
    exact ((continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).continuous.comp hc).continuousOn
  exact isUnit_flowDeformationMatrix ht₀ ht hu_cd.continuous.continuousOn
    (fun τ _ y z ↦ hlip τ y z) hu_diff hu_fderiv x

/-- Automatic positive definiteness of the Cauchy–Green tensor of `doubleGyreFlow` at every
`x ∈ ℝ²`. -/
theorem posDef_cauchyGreenTensor_doubleGyre (params : DoubleGyreParams) {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (x : EuclideanSpace ℝ (Fin 2)) :
    (cauchyGreenTensor (doubleGyreSmoothField params) a b t₀ t x).PosDef :=
  Matrix.posDef_rightCauchyGreen_of_isUnit
    (isUnit_flowDeformationMatrix_doubleGyre params ht₀ ht x)

private lemma barrier_lower_fwd {φ : ℝ → ℝ} {a s : ℝ}
    (hφ_cont : Continuous φ) (hφ_deriv : ∀ r : ℝ, φ r ≤ a → HasDerivAt φ 0 r)
    (hs : a ≤ φ s) :
    ∀ t : ℝ, s ≤ t → a ≤ φ t := by
  intro t hst
  by_contra ht
  rw [not_le] at ht
  let S : Set ℝ := Icc s t ∩ φ ⁻¹' Ici a
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hφ_cont)
  have hS_ne : S.Nonempty := ⟨s, ⟨le_rfl, hst⟩, hs⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hr ↦ hr.1.2⟩
  let r₀ : ℝ := sSup S
  have hr₀ : r₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hr₀t : r₀ < t :=
    lt_of_le_of_ne hr₀.1.2 fun heq ↦ by have h1 : a ≤ φ t := heq ▸ hr₀.2; linarith
  have hderiv_ioo : ∀ r ∈ Ioo r₀ t, HasDerivAt φ 0 r := fun r hr ↦ by
    have hr_not : r ∉ S := fun hrS ↦ (le_csSup hS_bdd hrS).not_gt hr.1
    have hr_lt : φ r < a := by_contra fun hge ↦
      hr_not ⟨⟨hr₀.1.1.trans hr.1.le, hr.2.le⟩, not_lt.mp hge⟩
    exact hφ_deriv r hr_lt.le
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hr₀t
    hφ_cont.continuousOn hderiv_ioo
  have h0 : φ t - φ r₀ = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hr₀t.ne')
  have hr₀_ge : a ≤ φ r₀ := hr₀.2
  linarith

private lemma barrier_lower {φ : ℝ → ℝ} {a s : ℝ}
    (hφ_cont : Continuous φ) (hφ_deriv : ∀ r : ℝ, φ r ≤ a → HasDerivAt φ 0 r)
    (hs : a ≤ φ s) :
    ∀ t : ℝ, a ≤ φ t := fun t ↦ by
  rcases le_total s t with hst | hts
  · exact barrier_lower_fwd hφ_cont hφ_deriv hs t hst
  · let ψ : ℝ → ℝ := fun r ↦ φ (2 * s - r)
    have hψ_cont : Continuous ψ := hφ_cont.comp (continuous_const.sub continuous_id)
    have hψ_deriv : ∀ r, ψ r ≤ a → HasDerivAt ψ 0 r := fun r hr ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ 2 * s - u) (-1) r := (hasDerivAt_id r).const_sub (2 * s)
      have hc := (hφ_deriv (2 * s - r) hr).comp r hl
      rwa [zero_mul] at hc
    have hsψ : a ≤ ψ s := by
      change a ≤ φ (2 * s - s)
      rw [show (2 : ℝ) * s - s = s by ring]
      exact hs
    have hres := barrier_lower_fwd hψ_cont hψ_deriv hsψ (2 * s - t) (by linarith)
    change a ≤ φ (2 * s - (2 * s - t)) at hres
    rwa [show (2 : ℝ) * s - (2 * s - t) = t by ring] at hres

private lemma barrier_upper {φ : ℝ → ℝ} {b s : ℝ}
    (hφ_cont : Continuous φ) (hφ_deriv : ∀ r : ℝ, b ≤ φ r → HasDerivAt φ 0 r)
    (hs : φ s ≤ b) :
    ∀ t : ℝ, φ t ≤ b := fun t ↦ by
  have hlow := barrier_lower (a := -b) hφ_cont.neg
    (fun r (hr : -φ r ≤ -b) ↦ ((hφ_deriv r (by linarith)).neg).congr_deriv neg_zero)
    (neg_le_neg hs) t
  exact neg_le_neg_iff.mp hlow

private lemma flowMapGlobal_doubleGyreBoxField_mem_box (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ doubleGyreBox) (t : ℝ) :
    flowMapGlobal (doubleGyreBoxField params) s p₀ t ∈ doubleGyreBox := by
  rw [mem_doubleGyreBox_iff] at hp₀ ⊢
  let γ := flowMapGlobal (doubleGyreBoxField params) s p₀
  have hγ : ∀ r : ℝ, HasDerivAt γ (doubleGyreBoxField params r (γ r)) r := fun r ↦
    hasDerivAt_flowMapGlobal (continuous_doubleGyreBoxField params)
      (lipschitz_doubleGyreBoxField params) s p₀ r
  have hφ0 : ∀ r : ℝ, HasDerivAt (fun u ↦ γ u 0) ((doubleGyreBoxField params r (γ r)) 0) r :=
    fun r ↦ (coordCLM 0).hasFDerivAt.comp_hasDerivAt r (hγ r)
  have hφ1 : ∀ r : ℝ, HasDerivAt (fun u ↦ γ u 1) ((doubleGyreBoxField params r (γ r)) 1) r :=
    fun r ↦ (coordCLM 1).hasFDerivAt.comp_hasDerivAt r (hγ r)
  have hc0 : Continuous (fun u ↦ γ u 0) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hφ0 r).continuousAt
  have hc1 : Continuous (fun u ↦ γ u 1) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hφ1 r).continuousAt
  have hs0 : γ s 0 = p₀ 0 := by rw [show γ s = p₀ from flowMapGlobal_init _ s p₀]
  have hs1 : γ s 1 = p₀ 1 := by rw [show γ s = p₀ from flowMapGlobal_init _ s p₀]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine barrier_lower hc0 (fun r hr ↦ ?_) (hs0 ▸ hp₀.1.1) t
    have h0 := doubleGyreField_zero_left params r
      (by rw [doubleGyreClamp_apply_zero, projIcc_of_le_left (by norm_num) hr])
    simpa [doubleGyreBoxField_apply, h0] using hφ0 r
  · refine barrier_upper hc0 (fun r hr ↦ ?_) (hs0 ▸ hp₀.1.2) t
    have h0 := doubleGyreField_zero_right params r
      (by rw [doubleGyreClamp_apply_zero, projIcc_of_right_le (by norm_num) hr])
    simpa [doubleGyreBoxField_apply, h0] using hφ0 r
  · refine barrier_lower hc1 (fun r hr ↦ ?_) (hs1 ▸ hp₀.2.1) t
    have h0 := doubleGyreField_zero_bottom params r
      (by rw [doubleGyreClamp_apply_one, projIcc_of_le_left (by norm_num) hr])
    simpa [doubleGyreBoxField_apply, h0] using hφ1 r
  · refine barrier_upper hc1 (fun r hr ↦ ?_) (hs1 ▸ hp₀.2.2) t
    have h0 := doubleGyreField_zero_top params r
      (by rw [doubleGyreClamp_apply_one, projIcc_of_right_le (by norm_num) hr])
    simpa [doubleGyreBoxField_apply, h0] using hφ1 r

/-- **Compatibility with the auxiliary box-clamped flow**: for any `p₀ ∈ doubleGyreBox`,
`doubleGyreFlow params s p₀ t` coincides with `flowMapGlobal (doubleGyreBoxField params) s p₀ t`
for all `t : ℝ`. -/
theorem doubleGyreFlow_eq_boxFlow_of_mem_box (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ doubleGyreBox) (t : ℝ) :
    doubleGyreFlow params s p₀ t = flowMapGlobal (doubleGyreBoxField params) s p₀ t := by
  obtain ⟨_, _, hlip⟩ := exists_lipschitz_doubleGyreSmoothField params
  let γ := flowMapGlobal (doubleGyreBoxField params) s p₀
  have hγ_init : γ s = p₀ := flowMapGlobal_init _ s p₀
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (doubleGyreSmoothField params τ (γ τ)) τ := fun τ ↦ by
    have hmem : γ τ ∈ doubleGyreBox := flowMapGlobal_doubleGyreBoxField_mem_box params s hp₀ τ
    have hd := hasDerivAt_flowMapGlobal (continuous_doubleGyreBoxField params)
      (lipschitz_doubleGyreBoxField params) s p₀ τ
    rw [doubleGyreBoxField_eq_of_mem_box params τ hmem,
      ← doubleGyreSmoothField_eq_of_mem_box params τ hmem] at hd
    exact hd
  exact (eq_flowMapGlobal_of_hasDerivAt (contDiff_doubleGyreSmoothField params).continuous hlip
    hγ_init hγ_deriv t).symm

/-- **Box invariance**: any trajectory of `doubleGyreFlow` starting inside `[0, 2] \times [0, 1]`
remains inside `[0, 2] \times [0, 1]` for all forward and backward times `t : ℝ`. -/
theorem doubleGyreFlow_mem_box (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ doubleGyreBox) (t : ℝ) :
    doubleGyreFlow params s p₀ t ∈ doubleGyreBox := by
  rw [doubleGyreFlow_eq_boxFlow_of_mem_box params s hp₀ t]
  exact flowMapGlobal_doubleGyreBoxField_mem_box params s hp₀ t

/-- **Exact unclamped ODE solution**: for any `p₀ ∈ doubleGyreBox`, `doubleGyreFlow params s p₀`
solves the unclamped double-gyre ODE `\dot{x}(t) = \mathbf{u}(t, x(t))` for every `t : ℝ`. -/
theorem hasDerivAt_doubleGyreFlow (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ doubleGyreBox) (t : ℝ) :
    HasDerivAt (doubleGyreFlow params s p₀)
      (doubleGyreField params t (doubleGyreFlow params s p₀ t)) t := by
  obtain ⟨_, _, hlip⟩ := exists_lipschitz_doubleGyreSmoothField params
  have hsm : HasDerivAt (doubleGyreFlow params s p₀)
      (doubleGyreSmoothField params t (doubleGyreFlow params s p₀ t)) t :=
    hasDerivAt_flowMapGlobal (contDiff_doubleGyreSmoothField params).continuous hlip s p₀ t
  rwa [doubleGyreSmoothField_eq_of_mem_box params t
    (doubleGyreFlow_mem_box params s hp₀ t)] at hsm

/-- **Uniqueness of box-confined trajectories**: any curve `γ : ℝ → ℝ²` satisfying `γ s = p₀`,
remaining inside `doubleGyreBox` for all `t : ℝ`, and solving the unclamped ODE
`\dot{\gamma}(t) = \mathbf{u}(t, \gamma(t))` coincides identically with `doubleGyreFlow`. -/
theorem eq_doubleGyreFlow_of_mem_box (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_init : γ s = p₀) (hγ_box : ∀ t : ℝ, γ t ∈ doubleGyreBox)
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (doubleGyreField params t (γ t)) t) (t : ℝ) :
    γ t = doubleGyreFlow params s p₀ t := by
  obtain ⟨_, _, hlip⟩ := exists_lipschitz_doubleGyreSmoothField params
  rw [doubleGyreFlow_apply]
  refine eq_flowMapGlobal_of_hasDerivAt (contDiff_doubleGyreSmoothField params).continuous hlip
    hγ_init (fun τ ↦ ?_) t
  rw [doubleGyreSmoothField_eq_of_mem_box params τ (hγ_box τ)]
  exact hγ_deriv τ

/-- **Stationary corners**: all four corners `(0, 0)`, `(2, 0)`, `(0, 1)`, `(2, 1)` of
`doubleGyreBox` are fixed points of `doubleGyreFlow` for all parameters and times. -/
theorem doubleGyreFlow_corner_eq (params : DoubleGyreParams) (s t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 = 0 ∨ p 0 = 2) (hy : p 1 = 0 ∨ p 1 = 1) :
    doubleGyreFlow params s p t = p := by
  have hp_box : p ∈ doubleGyreBox := by
    rw [mem_doubleGyreBox_iff]
    refine ⟨?_, ?_⟩
    · rcases hx with h | h <;> simp [h]
    · rcases hy with h | h <;> simp [h]
  have hzero : ∀ τ : ℝ, doubleGyreField params τ p = 0 := fun τ ↦ by
    ext i
    fin_cases i
    · rcases hx with h | h
      · exact doubleGyreField_zero_left params τ h
      · exact doubleGyreField_zero_right params τ h
    · rcases hy with h | h
      · exact doubleGyreField_zero_bottom params τ h
      · exact doubleGyreField_zero_top params τ h
  exact (eq_doubleGyreFlow_of_mem_box params s (γ := fun _ ↦ p) rfl
    (fun _ ↦ hp_box) (fun τ ↦ by simpa only [hzero τ] using hasDerivAt_const τ p) t).symm

/-- **Vertical-line invariance** along any `x = x₀` where `u_0(r, (x₀, y)) ≡ 0`. -/
theorem doubleGyreFlow_x_invariant {params : DoubleGyreParams} {x₀ : ℝ}
    (hx₀ : ∀ r y,
      doubleGyreField params r ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₀, y]) 0 = 0)
    (s t : ℝ) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ 0 = x₀) :
    doubleGyreFlow params s p₀ t 0 = x₀ := by
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreSmoothField params
  let γ := doubleGyreFlow params s p₀
  let φ : ℝ → ℝ := fun r ↦ γ r 0 - x₀
  have hγ_deriv : ∀ r : ℝ,
      HasDerivAt γ (doubleGyreSmoothField params r (γ r)) r := fun r ↦
    hasDerivAt_flowMapGlobal (contDiff_doubleGyreSmoothField params).continuous hlip s p₀ r
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ ((doubleGyreSmoothField params r (γ r)) 0) r :=
    fun r ↦ ((coordCLM 0).hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)).sub_const x₀
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun r ↦
    (hφ_deriv r).continuousAt
  have hbound : ∀ r : ℝ,
      ‖(doubleGyreSmoothField params r (γ r)) 0‖ ≤ K * ‖φ r‖ + 0 := fun r ↦ by
    let q : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₀, γ r 1]
    have hq0 : (doubleGyreSmoothField params r q) 0 = 0 := by
      rw [doubleGyreSmoothField_apply, PiLp.smul_apply, smul_eq_mul, hx₀ r (γ r 1), mul_zero]
    have hsub_norm : ‖γ r - q‖ = ‖φ r‖ := by
      have hsq : ‖γ r - q‖ ^ 2 = ‖φ r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, q, φ]
        have h1 : q 0 = x₀ := rfl
        have h2 : q 1 = γ r 1 := rfl
        rw [h1, h2]; ring
      nlinarith [norm_nonneg (γ r - q), norm_nonneg (φ r)]
    calc ‖(doubleGyreSmoothField params r (γ r)) 0‖
        = |(doubleGyreSmoothField params r (γ r) - doubleGyreSmoothField params r q) 0| := by
          rw [Real.norm_eq_abs, PiLp.sub_apply, hq0, sub_zero]
      _ ≤ ‖doubleGyreSmoothField params r (γ r) - doubleGyreSmoothField params r q‖ := by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (doubleGyreSmoothField params r (γ r) -
              doubleGyreSmoothField params r q) 0
      _ ≤ K * ‖γ r - q‖ := hlip r (γ r) q
      _ = K * ‖φ r‖ + 0 := by rw [hsub_norm, add_zero]
  have hinit : ‖φ s‖ ≤ 0 := by
    rw [show φ s = 0 by simp [φ, γ, hp₀], norm_zero]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := φ) (f' := fun r ↦ (doubleGyreSmoothField params r (γ r)) 0)
    (a := min s t) (b := max s t) (t₀ := s) (δ := 0) (K := K) (ε := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩ hφ_cont.continuousOn (fun r _ ↦ hφ_deriv r)
    hinit (fun r _ ↦ hbound r) t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [gronwallBound_ε0_δ0] at hgr
  linarith [norm_le_zero_iff.mp hgr, show φ t = doubleGyreFlow params s p₀ t 0 - x₀ from rfl]

/-- **Steady separatrix invariance**: when `params.eps = 0`, the vertical line `x = 1` is invariant
under `doubleGyreFlow`. -/
theorem doubleGyreFlow_one_x_of_eps_zero {params : DoubleGyreParams} (heps : params.eps = 0)
    (s t : ℝ) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ 0 = 1) :
    doubleGyreFlow params s p₀ t 0 = 1 :=
  doubleGyreFlow_x_invariant (fun r y ↦ by
    rw [doubleGyreField_apply_zero]
    change -Real.pi * params.A *
      Real.sin (Real.pi * doubleGyreG params r 1) * Real.cos (Real.pi * y) = 0
    rw [doubleGyreG_one_of_eps_zero heps r]; simp) s t hp₀

end BoxAndFlow

end Papers.arxiv_2212_12647
