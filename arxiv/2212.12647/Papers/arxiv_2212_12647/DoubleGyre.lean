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

public import Papers.arxiv_2212_12647.AdaptiveRefinement
public import Papers.arxiv_2212_12647.FlowAndFTLE
public import Papers.arxiv_2212_12647.OnTheFly
public import Papers.arxiv_2212_12647.WCVE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# The Double Gyre Benchmark Flow (`arXiv:2212.12647`, Section 4.1)

Formalization of the periodically varying double-gyre dynamical system, its Hamiltonian stream
function, $C^\infty$ regularity, exact divergence-freeness, domain box invariance on
$[0, 2] \times [0, 1]$, and end-to-end connections to FTLE, trajectory clustering, WCVE,
adaptive refinement, and *on-the-fly* complexity from Chau–Leung (`arXiv:2212.12647v1`,
Section 4.1):

1. **Parameters, stream function, and Hamiltonian velocity field**:
   `DoubleGyreParams`, `doubleGyreStdParams`, time-varying coefficients `doubleGyreA`,
   `doubleGyreB`, polynomial profile `doubleGyreG`, stream function `doubleGyreStream`, spatial
   derivative `doubleGyreDxG`, velocity field `doubleGyreField`, Hamiltonian identities
   (`hasDerivAt_doubleGyreStream_y`, `hasDerivAt_doubleGyreStream_x`), $C^\infty$ smoothness
   (`contDiff_doubleGyreField`), and exact divergence-freeness
   (`divergence_doubleGyreField_eq_zero`).
2. **Domain box $[0, 2] \times [0, 1]$, boundary tangency, global clamped flow, and invariance**:
   `doubleGyreBox`, 1-Lipschitz box projection `doubleGyreClamp`, boundary tangency on all four
   edges (`doubleGyreField_zero_left`, `doubleGyreField_zero_right`, `doubleGyreField_zero_bottom`,
   `doubleGyreField_zero_top`), explicit spatial Lipschitz constant `doubleGyreBoxLipConst` on
   $[0, 2] \times [0, 1]$, globally Lipschitz clamped extension `doubleGyreBoxField`, global flow
   `doubleGyreFlow`, forward-and-backward box invariance (`doubleGyreFlow_mem_box`), exact
   unclamped ODE solving (`hasDerivAt_doubleGyreFlow`, `eq_doubleGyreFlow_of_mem_box`), stationary
   corners (`doubleGyreFlow_corner_eq`), and invariance of the $x = 1$ separatrix when
   `params.eps = 0` (`doubleGyreFlow_one_x_of_eps_zero`).
3. **Benchmark grid (`131841`) and end-to-end Section 2–3 connections**:
   `doubleGyreGridPoint`, grid cardinality `513 * 257 = 131841`, discrete step sizes
   `15 / 150 = 0.1` and `320 / 3200 = 0.1`, discrete trajectories `doubleGyreTraj` with stepwise
   flow composition (`doubleGyreTraj_step_eq`), Grönwall FTLE bound (`doubleGyre_ftle_le`),
   nondegenerate double-gyre WCVE and descent/monotonicity theorem
   (`doubleGyreStd_wcve_nondegenerate_and_bounds`), and benchmark complexity bounds
   (`doubleGyre_benchmark_complexity`).

## Main declarations

- `DoubleGyreParams`, `doubleGyreStdParams`, `doubleGyreA`, `doubleGyreB`, `doubleGyreG`,
  `doubleGyreG_zero`, `doubleGyreG_two`, `doubleGyreG_one_of_eps_zero`, `doubleGyreStream`,
  `doubleGyreDxG`, `doubleGyreField`, `hasDerivAt_doubleGyreStream_y`,
  `hasDerivAt_doubleGyreStream_x`, `contDiff_doubleGyreField`,
  `divergence_doubleGyreField_eq_zero`.
- `doubleGyreBox`, `doubleGyreClamp`, `doubleGyreClamp_mem_box`, `doubleGyreClamp_eq_self_of_mem`,
  `lipschitzWith_doubleGyreClamp`, `doubleGyreField_zero_left`, `doubleGyreField_zero_right`,
  `doubleGyreField_zero_bottom`, `doubleGyreField_zero_top`, `doubleGyreBoxLipConst`,
  `doubleGyreField_lipschitzOn_box`, `doubleGyreBoxField`, `continuous_doubleGyreBoxField`,
  `lipschitz_doubleGyreBoxField`, `doubleGyreFlow`, `doubleGyreFlow_mem_box`,
  `hasDerivAt_doubleGyreFlow`, `eq_doubleGyreFlow_of_mem_box`, `doubleGyreFlow_corner_eq`,
  `doubleGyreFlow_one_x_of_eps_zero`.
- `doubleGyreGridPoint`, `doubleGyreGridPoint_mem_box`, `doubleGyreGrid_card`,
  `doubleGyre_timeStep_15`, `doubleGyre_timeStep_320`, `doubleGyreTraj`, `doubleGyreTraj_step_eq`,
  `doubleGyre_ftle_le`, `doubleGyreStd_wcve_nondegenerate_and_bounds`,
  `doubleGyre_benchmark_complexity`.

## Source correspondence

- `chaleu22_NonFormat.tex`
  (Section 4.1, , lines 342–549):
  - Stream function and parameters (lines 518–524): `DoubleGyreParams`, `doubleGyreStdParams`,
    `doubleGyreA`, `doubleGyreB`, `doubleGyreG`, `doubleGyreStream`, `doubleGyreDxG`,
    `doubleGyreField`, `hasDerivAt_doubleGyreStream_y`, `hasDerivAt_doubleGyreStream_x`,
    `contDiff_doubleGyreField`, `divergence_doubleGyreField_eq_zero`.
  - Domain box $[0, 2] \times [0, 1]$, mesh $\Delta x = \Delta y = 1/256$, and $M = 257 \times 513
    = 131841$ (lines 358, 448, 525, 541): `doubleGyreBox`, `doubleGyreFlow_mem_box`,
    `doubleGyreGridPoint`, `doubleGyreGrid_card`, `doubleGyre_timeStep_15`,
    `doubleGyre_timeStep_320`.
  - Benchmark connections to FTLE, WCVE (SD/MAD), Lloyd descent, adaptive refinement, and
    *on-the-fly-1 / 5 / 10* (lines 358, 402, 412, 439, 448, 484, 488–515, 527–549):
    `doubleGyreTraj`, `doubleGyreTraj_step_eq`, `doubleGyre_ftle_le`,
    `doubleGyreStd_wcve_nondegenerate_and_bounds`, `doubleGyre_benchmark_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_12647

open Filter Function Real Set Topology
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
`\epsilon = 0.1` (, line 524). -/
noncomputable def doubleGyreStdParams : DoubleGyreParams :=
  ⟨0.1, 2 * Real.pi / 10, 0.1⟩

/-- Unfolding lemma for `doubleGyreStdParams`. -/
lemma doubleGyreStdParams_def :
    doubleGyreStdParams = ⟨0.1, 2 * Real.pi / 10, 0.1⟩ := rfl

/-- Time-dependent quadratic coefficient `a(t) = \epsilon \sin(\omega t)`. -/
noncomputable def doubleGyreA (params : DoubleGyreParams) (t : ℝ) : ℝ :=
  params.eps * Real.sin (params.omega * t)

/-- Unfolding lemma for `doubleGyreA`. -/
lemma doubleGyreA_def (params : DoubleGyreParams) :
    doubleGyreA params = fun t ↦ params.eps * Real.sin (params.omega * t) := rfl

/-- Pointwise evaluation of `doubleGyreA`. -/
@[simp, grind =]
lemma doubleGyreA_apply (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreA params t = params.eps * Real.sin (params.omega * t) := rfl

/-- Time-dependent linear coefficient `b(t) = 1 - 2\epsilon \sin(\omega t)`. -/
noncomputable def doubleGyreB (params : DoubleGyreParams) (t : ℝ) : ℝ :=
  1 - 2 * params.eps * Real.sin (params.omega * t)

/-- Unfolding lemma for `doubleGyreB`. -/
lemma doubleGyreB_def (params : DoubleGyreParams) :
    doubleGyreB params = fun t ↦ 1 - 2 * params.eps * Real.sin (params.omega * t) := rfl

/-- Pointwise evaluation of `doubleGyreB`. -/
@[simp, grind =]
lemma doubleGyreB_apply (params : DoubleGyreParams) (t : ℝ) :
    doubleGyreB params t = 1 - 2 * params.eps * Real.sin (params.omega * t) := rfl

/-- Spatial distortion polynomial `g(x, t) = a(t) x^2 + b(t) x`. -/
noncomputable def doubleGyreG (params : DoubleGyreParams) (t x : ℝ) : ℝ :=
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
noncomputable def doubleGyreStream (params : DoubleGyreParams) (t x y : ℝ) : ℝ :=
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
noncomputable def doubleGyreDxG (params : DoubleGyreParams) (t x : ℝ) : ℝ :=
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

private lemma hasDerivAt_doubleGyreDxG (params : DoubleGyreParams) (t x : ℝ) :
    HasDerivAt (fun r ↦ doubleGyreDxG params t r) (2 * doubleGyreA params t) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * doubleGyreA params t * r) (2 * doubleGyreA params t) x :=
    ((hasDerivAt_id' x).const_mul (2 * doubleGyreA params t)).congr_deriv (mul_one _)
  exact h1.add_const (doubleGyreB params t)

/-- Time-periodic double-gyre Hamiltonian velocity field
`\mathbf{u}(t, (x, y)) = (-\partial_y \psi, \partial_x \psi)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleGyreField (params : DoubleGyreParams) (t : ℝ)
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
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * p 1) * Real.pi) (p 1) :=
    hlin.sin
  have hmul := hsin.const_mul (params.A * Real.sin (Real.pi * doubleGyreG params t (p 0)))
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
  have hsin : HasDerivAt (fun x ↦ Real.sin (Real.pi * doubleGyreG params t x))
      (Real.cos (Real.pi * doubleGyreG params t (p 0)) *
        (Real.pi * doubleGyreDxG params t (p 0))) (p 0) :=
    hg.sin
  have hmul := (hsin.const_mul params.A).mul_const (Real.sin (Real.pi * p 1))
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
      fun i : Fin 2 ↦ doubleGyreField params q.1 q.2 i) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
  have hcomp : uncurry (doubleGyreField params) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          fun i : Fin 2 ↦ doubleGyreField params q.1 q.2 i) := by
    funext ⟨t, p⟩
    ext i
    simp [uncurry]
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
        (Real.pi * doubleGyreDxG params t (p 0))) • coordCLM 0) p := by
    refine hpi_g.sin.congr_fderiv ?_
    ext v
    simp [smul_smul, mul_comm]
  have hcos_g : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (Real.pi * doubleGyreG params t (q 0)))
      ((-Real.sin (Real.pi * doubleGyreG params t (p 0)) *
        (Real.pi * doubleGyreDxG params t (p 0))) • coordCLM 0) p := by
    refine hpi_g.cos.congr_fderiv ?_
    ext v
    simp [smul_smul]
  have hpi_y : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * q 1)
      (Real.pi • coordCLM 1) p :=
    hy.const_mul Real.pi
  have hcos_y : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.pi * q 1))
      ((-Real.sin (Real.pi * p 1) * Real.pi) • coordCLM 1) p := by
    refine hpi_y.cos.congr_fderiv ?_
    ext v
    simp [smul_smul]
  have hsin_y : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * q 1))
      ((Real.cos (Real.pi * p 1) * Real.pi) • coordCLM 1) p := by
    refine hpi_y.sin.congr_fderiv ?_
    ext v
    simp [smul_smul, mul_comm]
  have hdxg : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreDxG params t (q 0))
      ((2 * doubleGyreA params t) • coordCLM 0) p := by
    simpa only [doubleGyreDxG_def] using
      (hx.const_mul (2 * doubleGyreA params t)).add_const (doubleGyreB params t)
  have hf0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreField params t q 0)
      (J 0 0 • coordCLM 0 + J 0 1 • coordCLM 1) p := by
    refine ((hsin_g.const_mul (-Real.pi * params.A)).mul hcos_y).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, J, doubleGyreJac, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hf1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreField params t q 1)
      (J 1 0 • coordCLM 0 + J 1 1 • coordCLM 1) p := by
    refine (((hdxg.const_mul (Real.pi * params.A)).mul hcos_g).mul hsin_y).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, J, doubleGyreJac,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpi : HasFDerivAt (fun q ↦ fun i : Fin 2 ↦ doubleGyreField params t q i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ J i 0 • coordCLM 0 + J i 1 • coordCLM 1) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
  have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  dsimp only [J]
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

/-! ### 2. Domain Box $[0, 2] \times [0, 1]$, Boundary Tangency, Clamped Flow, and Invariance -/

section BoxAndFlow

/-- Computational domain box `[0, 2] \times [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def doubleGyreBox : Set (EuclideanSpace ℝ (Fin 2)) :=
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
  refine ⟨convex_Icc (0 : ℝ) 2 hp.1 hq.1 ha hb hab,
    convex_Icc (0 : ℝ) 1 hp.2 hq.2 ha hb hab⟩

/-- Coordinatewise projection onto `[0, 2] \times [0, 1]`. -/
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
    have h1 : |u - v| ≥ 0 := abs_nonneg _
    have h2 : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
    have h3 : v ≤ u + |u - v| := by linarith [neg_le_abs (u - v)]
    constructor
    · have hle : min b v - |u - v| ≤ min b u :=
        le_min (by linarith [min_le_left b v]) (by linarith [min_le_right b v])
      linarith
    · have hle : min b u - |u - v| ≤ min b v :=
        le_min (by linarith [min_le_left b u]) (by linarith [min_le_right b u])
      linarith
  have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := fun u v ↦ by
    rw [abs_le]
    have h1 : |u - v| ≥ 0 := abs_nonneg _
    have h2 : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
    have h3 : v ≤ u + |u - v| := by linarith [neg_le_abs (u - v)]
    constructor
    · linarith [max_le (by linarith [le_max_left a u] : a ≤ max a u + |u - v|)
        (by linarith [le_max_right a u] : v ≤ max a u + |u - v|)]
    · linarith [max_le (by linarith [le_max_left a v] : a ≤ max a v + |u - v|)
        (by linarith [le_max_right a v] : u ≤ max a v + |u - v|)]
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
  simp [hp]

/-- Boundary tangency on the right edge `x = 2`: `u_0 = 0`. -/
theorem doubleGyreField_zero_right (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 = 2) :
    doubleGyreField params t p 0 = 0 := by
  rw [doubleGyreField_apply_zero, hp, doubleGyreG_two,
    show Real.pi * 2 = 2 * Real.pi by ring, Real.sin_two_mul]
  simp

/-- Boundary tangency on the bottom edge `y = 0`: `u_1 = 0`. -/
theorem doubleGyreField_zero_bottom (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 = 0) :
    doubleGyreField params t p 1 = 0 := by
  simp [hp]

/-- Boundary tangency on the top edge `y = 1`: `u_1 = 0`. -/
theorem doubleGyreField_zero_top (params : DoubleGyreParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 = 1) :
    doubleGyreField params t p 1 = 0 := by
  simp [hp]

/-- Explicit spatial Lipschitz constant for `doubleGyreField params t` on `[0, 2] \times [0, 1]`. -/
noncomputable def doubleGyreBoxLipConst (params : DoubleGyreParams) : ℝ :=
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
  rw [doubleGyreBoxLipConst_def]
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

/-- Spatial Fréchet derivative norm bound on `[0, 2] \times [0, 1]`. -/
theorem norm_fderiv_doubleGyreField_le (params : DoubleGyreParams) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ doubleGyreBox) :
    ‖fderiv ℝ (doubleGyreField params t) z‖ ≤ doubleGyreBoxLipConst params := by
  rw [mem_doubleGyreBox_iff] at hz
  rw [(hasFDerivAt_doubleGyreField params t z).fderiv]
  refine (Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm _).trans ?_
  refine (frobenius_norm_fin2_le_sum_abs _).trans ?_
  set J := doubleGyreJac params t z
  have hdxg := abs_doubleGyreDxG_le params t hz.1
  have ha := abs_doubleGyreA_le params t
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have h00 : |J 0 0| ≤ Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) := by
    change |-Real.pi ^ 2 * params.A * doubleGyreDxG params t (z 0) *
      Real.cos (Real.pi * doubleGyreG params t (z 0)) * Real.cos (Real.pi * z 1)| ≤ _
    simp only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi)]
    calc Real.pi ^ 2 * |params.A| * |doubleGyreDxG params t (z 0)| *
          |Real.cos (Real.pi * doubleGyreG params t (z 0))| * |Real.cos (Real.pi * z 1)|
        ≤ Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) := by ring
  have h01 : |J 0 1| ≤ Real.pi ^ 2 * |params.A| := by
    change |Real.pi ^ 2 * params.A * Real.sin (Real.pi * doubleGyreG params t (z 0)) *
      Real.sin (Real.pi * z 1)| ≤ _
    simp only [abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
    calc Real.pi ^ 2 * |params.A| *
          |Real.sin (Real.pi * doubleGyreG params t (z 0))| * |Real.sin (Real.pi * z 1)|
        ≤ Real.pi ^ 2 * |params.A| * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ = Real.pi ^ 2 * |params.A| := by ring
  have h10 : |J 1 0| ≤
      Real.pi * |params.A| * (2 * |params.eps| + Real.pi * (1 + 2 * |params.eps|) ^ 2) := by
    change |Real.pi * params.A *
      (2 * doubleGyreA params t * Real.cos (Real.pi * doubleGyreG params t (z 0)) -
        Real.pi * doubleGyreDxG params t (z 0) ^ 2 *
          Real.sin (Real.pi * doubleGyreG params t (z 0))) *
      Real.sin (Real.pi * z 1)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpi_nn]
    have hmid : |2 * doubleGyreA params t * Real.cos (Real.pi * doubleGyreG params t (z 0)) -
        Real.pi * doubleGyreDxG params t (z 0) ^ 2 *
          Real.sin (Real.pi * doubleGyreG params t (z 0))| ≤
        2 * |params.eps| + Real.pi * (1 + 2 * |params.eps|) ^ 2 := by
      have ht1 : |2 * doubleGyreA params t *
          Real.cos (Real.pi * doubleGyreG params t (z 0))| ≤ 2 * |params.eps| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |doubleGyreA params t| * |Real.cos (Real.pi * doubleGyreG params t (z 0))|
            ≤ 2 * |params.eps| * 1 := by
              have hcos := Real.abs_cos_le_one (Real.pi * doubleGyreG params t (z 0))
              gcongr
          _ = 2 * |params.eps| := by ring
      have ht2 : |Real.pi * doubleGyreDxG params t (z 0) ^ 2 *
          Real.sin (Real.pi * doubleGyreG params t (z 0))| ≤
          Real.pi * (1 + 2 * |params.eps|) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpi_nn, abs_pow]
        calc Real.pi * |doubleGyreDxG params t (z 0)| ^ 2 *
              |Real.sin (Real.pi * doubleGyreG params t (z 0))|
            ≤ Real.pi * (1 + 2 * |params.eps|) ^ 2 * 1 := by
              have hsin := Real.abs_sin_le_one (Real.pi * doubleGyreG params t (z 0))
              gcongr
          _ = Real.pi * (1 + 2 * |params.eps|) ^ 2 := by ring
      exact (abs_sub _ _).trans (add_le_add ht1 ht2)
    calc Real.pi * |params.A| *
          |2 * doubleGyreA params t * Real.cos (Real.pi * doubleGyreG params t (z 0)) -
            Real.pi * doubleGyreDxG params t (z 0) ^ 2 *
              Real.sin (Real.pi * doubleGyreG params t (z 0))| *
          |Real.sin (Real.pi * z 1)|
        ≤ Real.pi * |params.A| * (2 * |params.eps| + Real.pi * (1 + 2 * |params.eps|) ^ 2) * 1 := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = Real.pi * |params.A| * (2 * |params.eps| + Real.pi * (1 + 2 * |params.eps|) ^ 2) := by
          ring
  have h11 : |J 1 1| ≤ Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) := by
    change |Real.pi ^ 2 * params.A * doubleGyreDxG params t (z 0) *
      Real.cos (Real.pi * doubleGyreG params t (z 0)) * Real.cos (Real.pi * z 1)| ≤ _
    simp only [abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
    calc Real.pi ^ 2 * |params.A| * |doubleGyreDxG params t (z 0)| *
          |Real.cos (Real.pi * doubleGyreG params t (z 0))| * |Real.cos (Real.pi * z 1)|
        ≤ Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = Real.pi ^ 2 * |params.A| * (1 + 2 * |params.eps|) := by ring
  rw [doubleGyreBoxLipConst_def]
  linarith

/-- Spatial Lipschitz continuity of `doubleGyreField params t` on `doubleGyreBox`. -/
theorem doubleGyreField_lipschitzOn_box (params : DoubleGyreParams) (t : ℝ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ doubleGyreBox) (hq : q ∈ doubleGyreBox) :
    ‖doubleGyreField params t p - doubleGyreField params t q‖ ≤
      doubleGyreBoxLipConst params * ‖p - q‖ :=
  convex_doubleGyreBox.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_doubleGyreField params t z).differentiableAt)
    (fun _ hz ↦ norm_fderiv_doubleGyreField_le params t hz) hq hp

/-- Box-clamped globally Lipschitz extension of `doubleGyreField` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleGyreBoxField (params : DoubleGyreParams) (t : ℝ)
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
  rw [doubleGyreBoxField_apply, doubleGyreClamp_eq_self_of_mem hp]

/-- Joint continuity of `(t, p) \mapsto doubleGyreBoxField params t p` on `ℝ × ℝ²`. -/
theorem continuous_doubleGyreBoxField (params : DoubleGyreParams) :
    Continuous (uncurry (doubleGyreBoxField params)) := by
  have hcomp : uncurry (doubleGyreBoxField params) =
      fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        uncurry (doubleGyreField params) (q.1, doubleGyreClamp q.2) := by
    funext ⟨t, p⟩
    rfl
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

/-- Global-in-time flow map `\Phi_s^t(p_0)` of the box-clamped double-gyre velocity field. -/
noncomputable def doubleGyreFlow (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  flowMapGlobal (doubleGyreBoxField params) s p₀ t

/-- Unfolding lemma for `doubleGyreFlow`. -/
lemma doubleGyreFlow_def (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreFlow params s p₀ t = flowMapGlobal (doubleGyreBoxField params) s p₀ t := rfl

/-- Pointwise evaluation of `doubleGyreFlow`. -/
@[simp, grind =]
lemma doubleGyreFlow_apply (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    doubleGyreFlow params s p₀ t = flowMapGlobal (doubleGyreBoxField params) s p₀ t := rfl

/-- Initial condition `doubleGyreFlow params s p₀ s = p₀`. -/
theorem doubleGyreFlow_init (params : DoubleGyreParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlow params s p₀ s = p₀ := by
  rw [doubleGyreFlow_apply, flowMapGlobal_init]

/-- Flow cocycle composition law for `doubleGyreFlow`. -/
theorem doubleGyreFlow_comp (params : DoubleGyreParams) (t₀ s t : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlow params s (doubleGyreFlow params t₀ p₀ s) t =
      doubleGyreFlow params t₀ p₀ t := by
  rw [doubleGyreFlow_apply, doubleGyreFlow_apply, doubleGyreFlow_apply]
  exact flowMapGlobal_comp (continuous_doubleGyreBoxField params)
    (lipschitz_doubleGyreBoxField params) t₀ s t p₀

private lemma barrier_lower {φ : ℝ → ℝ} {a s : ℝ}
    (hφ_cont : Continuous φ) (hφ_deriv : ∀ r : ℝ, φ r ≤ a → HasDerivAt φ 0 r)
    (hs : a ≤ φ s) :
    ∀ t : ℝ, a ≤ φ t := by
  intro t
  by_contra ht
  rw [not_le] at ht
  rcases le_total s t with hst | hts
  · let S : Set ℝ := Icc s t ∩ φ ⁻¹' Ici a
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hφ_cont)
    have hS_ne : S.Nonempty := ⟨s, ⟨le_rfl, hst⟩, hs⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hr ↦ hr.1.2⟩
    let r₀ : ℝ := sSup S
    have hr₀ : r₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hr₀t : r₀ < t :=
      lt_of_le_of_ne hr₀.1.2 fun heq ↦ by have h1 : a ≤ φ t := heq ▸ hr₀.2; linarith
    have hderiv_ioo : ∀ r ∈ Ioo r₀ t, HasDerivAt φ 0 r := fun r hr ↦ by
      have hr_not : r ∉ S := fun hrS ↦ (le_csSup hS_bdd hrS).not_gt hr.1
      have hr_lt : φ r < a := by
        by_contra hge
        rw [not_lt] at hge
        exact hr_not ⟨⟨hr₀.1.1.trans hr.1.le, hr.2.le⟩, hge⟩
      exact hφ_deriv r hr_lt.le
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hr₀t
      hφ_cont.continuousOn hderiv_ioo
    have hne : t - r₀ ≠ 0 := sub_ne_zero.mpr hr₀t.ne'
    have hEq : φ t = φ r₀ := by
      have h0 : φ t - φ r₀ = 0 := by
        have hdiv := hc.symm
        rw [div_eq_zero_iff] at hdiv
        rcases hdiv with h | h
        · exact h
        · exact absurd h hne
      linarith
    have hr₀_ge : a ≤ φ r₀ := hr₀.2
    linarith
  · let S : Set ℝ := Icc t s ∩ φ ⁻¹' Ici a
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hφ_cont)
    have hS_ne : S.Nonempty := ⟨s, ⟨hts, le_rfl⟩, hs⟩
    have hS_bdd : BddBelow S := ⟨t, fun _ hr ↦ hr.1.1⟩
    let r₀ : ℝ := sInf S
    have hr₀ : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htr₀ : t < r₀ :=
      lt_of_le_of_ne hr₀.1.1 fun heq ↦ by have h1 : a ≤ φ t := heq.symm ▸ hr₀.2; linarith
    have hderiv_ioo : ∀ r ∈ Ioo t r₀, HasDerivAt φ 0 r := fun r hr ↦ by
      have hr_not : r ∉ S := fun hrS ↦ (csInf_le hS_bdd hrS).not_gt hr.2
      have hr_lt : φ r < a := by
        by_contra hge
        rw [not_lt] at hge
        exact hr_not ⟨⟨hr.1.le, hr.2.le.trans hr₀.1.2⟩, hge⟩
      exact hφ_deriv r hr_lt.le
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) htr₀
      hφ_cont.continuousOn hderiv_ioo
    have hne : r₀ - t ≠ 0 := sub_ne_zero.mpr htr₀.ne'
    have hEq : φ r₀ = φ t := by
      have h0 : φ r₀ - φ t = 0 := by
        have hdiv := hc.symm
        rw [div_eq_zero_iff] at hdiv
        rcases hdiv with h | h
        · exact h
        · exact absurd h hne
      linarith
    have hr₀_ge : a ≤ φ r₀ := hr₀.2
    linarith

private lemma barrier_upper {φ : ℝ → ℝ} {b s : ℝ}
    (hφ_cont : Continuous φ) (hφ_deriv : ∀ r : ℝ, b ≤ φ r → HasDerivAt φ 0 r)
    (hs : φ s ≤ b) :
    ∀ t : ℝ, φ t ≤ b := by
  have hlow : ∀ t : ℝ, -b ≤ -φ t :=
    barrier_lower hφ_cont.neg
      (fun r hr ↦ ((hφ_deriv r (by linarith)).neg).congr_deriv neg_zero)
      (by linarith)
  intro t
  linarith [hlow t]

/-- **Box invariance**: any trajectory of `doubleGyreFlow` starting inside `[0, 2] \times [0, 1]`
remains inside `[0, 2] \times [0, 1]` for all forward and backward times `t : ℝ`. -/
theorem doubleGyreFlow_mem_box (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ doubleGyreBox) (t : ℝ) :
    doubleGyreFlow params s p₀ t ∈ doubleGyreBox := by
  rw [mem_doubleGyreBox_iff] at hp₀ ⊢
  let γ := doubleGyreFlow params s p₀
  have hγ_deriv : ∀ r : ℝ,
      HasDerivAt γ (doubleGyreBoxField params r (γ r)) r := fun r ↦
    hasDerivAt_flowMapGlobal (continuous_doubleGyreBoxField params)
      (lipschitz_doubleGyreBoxField params) s p₀ r
  let φ₀ : ℝ → ℝ := fun r ↦ γ r 0
  let φ₁ : ℝ → ℝ := fun r ↦ γ r 1
  have hφ₀_deriv : ∀ r : ℝ, HasDerivAt φ₀ ((doubleGyreBoxField params r (γ r)) 0) r :=
    fun r ↦ (coordCLM 0).hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)
  have hφ₁_deriv : ∀ r : ℝ, HasDerivAt φ₁ ((doubleGyreBoxField params r (γ r)) 1) r :=
    fun r ↦ (coordCLM 1).hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)
  have hφ₀_cont : Continuous φ₀ := continuous_iff_continuousAt.mpr fun r ↦
    (hφ₀_deriv r).continuousAt
  have hφ₁_cont : Continuous φ₁ := continuous_iff_continuousAt.mpr fun r ↦
    (hφ₁_deriv r).continuousAt
  have hs₀ : φ₀ s = p₀ 0 := by simp [φ₀, γ]
  have hs₁ : φ₁ s = p₀ 1 := by simp [φ₁, γ]
  have hx_low : 0 ≤ φ₀ t := by
    refine barrier_lower hφ₀_cont (fun r hr ↦ ?_) (hs₀ ▸ hp₀.1.1) t
    have hclamp : doubleGyreClamp (γ r) 0 = 0 := by
      rw [doubleGyreClamp_apply_zero, projIcc_of_le_left (by norm_num) hr]
    have hzero : (doubleGyreBoxField params r (γ r)) 0 = 0 := by
      rw [doubleGyreBoxField_apply]
      exact doubleGyreField_zero_left params r hclamp
    simpa only [hzero] using hφ₀_deriv r
  have hx_up : φ₀ t ≤ 2 := by
    refine barrier_upper hφ₀_cont (fun r hr ↦ ?_) (hs₀ ▸ hp₀.1.2) t
    have hclamp : doubleGyreClamp (γ r) 0 = 2 := by
      rw [doubleGyreClamp_apply_zero, projIcc_of_right_le (by norm_num) hr]
    have hzero : (doubleGyreBoxField params r (γ r)) 0 = 0 := by
      rw [doubleGyreBoxField_apply]
      exact doubleGyreField_zero_right params r hclamp
    simpa only [hzero] using hφ₀_deriv r
  have hy_low : 0 ≤ φ₁ t := by
    refine barrier_lower hφ₁_cont (fun r hr ↦ ?_) (hs₁ ▸ hp₀.2.1) t
    have hclamp : doubleGyreClamp (γ r) 1 = 0 := by
      rw [doubleGyreClamp_apply_one, projIcc_of_le_left (by norm_num) hr]
    have hzero : (doubleGyreBoxField params r (γ r)) 1 = 0 := by
      rw [doubleGyreBoxField_apply]
      exact doubleGyreField_zero_bottom params r hclamp
    simpa only [hzero] using hφ₁_deriv r
  have hy_up : φ₁ t ≤ 1 := by
    refine barrier_upper hφ₁_cont (fun r hr ↦ ?_) (hs₁ ▸ hp₀.2.2) t
    have hclamp : doubleGyreClamp (γ r) 1 = 1 := by
      rw [doubleGyreClamp_apply_one, projIcc_of_right_le (by norm_num) hr]
    have hzero : (doubleGyreBoxField params r (γ r)) 1 = 0 := by
      rw [doubleGyreBoxField_apply]
      exact doubleGyreField_zero_top params r hclamp
    simpa only [hzero] using hφ₁_deriv r
  exact ⟨⟨hx_low, hx_up⟩, ⟨hy_low, hy_up⟩⟩

/-- **Exact unclamped ODE solution**: for any `p₀ ∈ doubleGyreBox`, `doubleGyreFlow params s p₀`
solves the unclamped double-gyre ODE `\dot{x}(t) = \mathbf{u}(t, x(t))` for every `t : ℝ`. -/
theorem hasDerivAt_doubleGyreFlow (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ doubleGyreBox) (t : ℝ) :
    HasDerivAt (doubleGyreFlow params s p₀)
      (doubleGyreField params t (doubleGyreFlow params s p₀ t)) t := by
  have hclamped : HasDerivAt (doubleGyreFlow params s p₀)
      (doubleGyreBoxField params t (doubleGyreFlow params s p₀ t)) t :=
    hasDerivAt_flowMapGlobal (continuous_doubleGyreBoxField params)
      (lipschitz_doubleGyreBoxField params) s p₀ t
  rwa [doubleGyreBoxField_eq_of_mem_box params t
    (doubleGyreFlow_mem_box params s hp₀ t)] at hclamped

/-- **Uniqueness of box-confined trajectories**: any curve `γ : ℝ → ℝ²` satisfying `γ s = p₀`,
remaining inside `doubleGyreBox` for all `t : ℝ`, and solving the unclamped ODE
`\dot{\gamma}(t) = \mathbf{u}(t, \gamma(t))` coincides identically with `doubleGyreFlow`. -/
theorem eq_doubleGyreFlow_of_mem_box (params : DoubleGyreParams) (s : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_init : γ s = p₀) (hγ_box : ∀ t : ℝ, γ t ∈ doubleGyreBox)
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (doubleGyreField params t (γ t)) t) (t : ℝ) :
    γ t = doubleGyreFlow params s p₀ t := by
  rw [doubleGyreFlow_apply]
  refine eq_flowMapGlobal_of_hasDerivAt (continuous_doubleGyreBoxField params)
    (lipschitz_doubleGyreBoxField params) hγ_init (fun τ ↦ ?_) t
  rw [doubleGyreBoxField_eq_of_mem_box params τ (hγ_box τ)]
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

/-- **Steady separatrix invariance**: when `params.eps = 0`, the vertical line `x = 1` is invariant
under `doubleGyreFlow`. -/
theorem doubleGyreFlow_one_x_of_eps_zero {params : DoubleGyreParams} (heps : params.eps = 0)
    (s t : ℝ) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ 0 = 1) :
    doubleGyreFlow params s p₀ t 0 = 1 := by
  let γ := doubleGyreFlow params s p₀
  let φ : ℝ → ℝ := fun r ↦ γ r 0 - 1
  have hγ_deriv : ∀ r : ℝ,
      HasDerivAt γ (doubleGyreBoxField params r (γ r)) r := fun r ↦
    hasDerivAt_flowMapGlobal (continuous_doubleGyreBoxField params)
      (lipschitz_doubleGyreBoxField params) s p₀ r
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ ((doubleGyreBoxField params r (γ r)) 0) r :=
    fun r ↦ ((coordCLM 0).hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)).sub_const 1
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun r ↦
    (hφ_deriv r).continuousAt
  have hbound : ∀ r : ℝ,
      ‖(doubleGyreBoxField params r (γ r)) 0‖ ≤
        doubleGyreBoxLipConst params * ‖φ r‖ + 0 := fun r ↦ by
    let q : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, γ r 1]
    have hq0_eq : q 0 = 1 := rfl
    have hq_clamp : doubleGyreClamp q 0 = 1 := by
      rw [doubleGyreClamp_apply_zero, hq0_eq]
      exact congrArg Subtype.val
        (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) (by constructor <;> norm_num))
    have hq0 : (doubleGyreBoxField params r q) 0 = 0 := by
      rw [doubleGyreBoxField_apply, doubleGyreField_apply_zero, hq_clamp,
        doubleGyreG_one_of_eps_zero heps r]
      simp
    have hsub_norm : ‖γ r - q‖ = ‖φ r‖ := by
      have hsq : ‖γ r - q‖ ^ 2 = ‖φ r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, q, φ]
        have h1 : q 0 = 1 := rfl
        have h2 : q 1 = γ r 1 := rfl
        rw [h1, h2]
        ring
      nlinarith [norm_nonneg (γ r - q), norm_nonneg (φ r)]
    calc ‖(doubleGyreBoxField params r (γ r)) 0‖
        = |(doubleGyreBoxField params r (γ r) - doubleGyreBoxField params r q) 0| := by
          rw [Real.norm_eq_abs, PiLp.sub_apply, hq0, sub_zero]
      _ ≤ ‖doubleGyreBoxField params r (γ r) - doubleGyreBoxField params r q‖ := by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (doubleGyreBoxField params r (γ r) - doubleGyreBoxField params r q) 0
      _ ≤ doubleGyreBoxLipConst params * ‖γ r - q‖ :=
          lipschitz_doubleGyreBoxField params r (γ r) q
      _ = doubleGyreBoxLipConst params * ‖φ r‖ + 0 := by rw [hsub_norm, add_zero]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := φ) (f' := fun r ↦ (doubleGyreBoxField params r (γ r)) 0)
    (a := min s t) (b := max s t) (t₀ := s) (δ := 0) (K := doubleGyreBoxLipConst params)
    (ε := 0) ⟨min_le_left _ _, le_max_left _ _⟩ hφ_cont.continuousOn
    (fun r _ ↦ hφ_deriv r) (by simp [φ, γ, hp₀]) (fun r _ ↦ hbound r) t
    ⟨min_le_right _ _, le_max_right _ _⟩
  rw [gronwallBound_ε0_δ0] at hgr
  have hzero : φ t = 0 := norm_le_zero_iff.mp hgr
  linarith [show φ t = doubleGyreFlow params s p₀ t 0 - 1 from rfl]

end BoxAndFlow

/-! ### 3. Benchmark Grid (`131841`) and End-to-End Connections to Sections 2 & 3 -/

section BenchmarkAndConnections

/-- Benchmark spatial mesh point `(i / 256, j / 256)` on the `513 × 257` grid partitioning
`[0, 2] \times [0, 1]` with `\Delta x = \Delta y = 1 / 256` (Section 4.1, lines 525, 541). -/
noncomputable def doubleGyreGridPoint (i : Fin 513) (j : Fin 257) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(i : ℝ) / 256, (j : ℝ) / 256]

/-- Unfolding lemma for `doubleGyreGridPoint`. -/
lemma doubleGyreGridPoint_def (i : Fin 513) (j : Fin 257) :
    doubleGyreGridPoint i j =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(i : ℝ) / 256, (j : ℝ) / 256] := rfl

/-- First coordinate of `doubleGyreGridPoint`. -/
@[simp, grind =]
lemma doubleGyreGridPoint_apply_zero (i : Fin 513) (j : Fin 257) :
    doubleGyreGridPoint i j 0 = (i : ℝ) / 256 := rfl

/-- Second coordinate of `doubleGyreGridPoint`. -/
@[simp, grind =]
lemma doubleGyreGridPoint_apply_one (i : Fin 513) (j : Fin 257) :
    doubleGyreGridPoint i j 1 = (j : ℝ) / 256 := rfl

/-- Every benchmark mesh point `doubleGyreGridPoint i j` lies inside `doubleGyreBox`. -/
theorem doubleGyreGridPoint_mem_box (i : Fin 513) (j : Fin 257) :
    doubleGyreGridPoint i j ∈ doubleGyreBox := by
  rw [mem_doubleGyreBox_iff, doubleGyreGridPoint_apply_zero, doubleGyreGridPoint_apply_one]
  have hi_le : (i : ℝ) ≤ 512 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hj_le : (j : ℝ) ≤ 256 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  refine ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩

/-- Exact benchmark grid point count `513 * 257 = 131841` (Section 4.1, line 541). -/
theorem doubleGyreGrid_card :
    (513 : ℕ) * 257 = 131841 ∧ Fintype.card (Fin 513 × Fin 257) = 131841 := by
  refine ⟨by norm_num, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Benchmark time step `\Delta t = 15 / 150 = 0.1` for the `T = 15` simulations
(, line 358). -/
theorem doubleGyre_timeStep_15 : timeStep 15 150 = 0.1 := by
  rw [timeStep_apply]
  norm_num

/-- Benchmark time step `\Delta t = 320 / 3200 = 0.1` for the long-time `T = 320` simulation
(, lines 448, 541). -/
theorem doubleGyre_timeStep_320 : timeStep 320 3200 = 0.1 := by
  rw [timeStep_apply]
  norm_num

/-- Discrete trajectory matrix `2 \times (n + 1)` generated by `doubleGyreFlow` on
`[t₀, t₀ + T]` via `trajectoryMatrixGlobal`. -/
noncomputable def doubleGyreTraj (params : DoubleGyreParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  trajectoryMatrixGlobal (doubleGyreBoxField params) t₀ T n x₀

/-- Unfolding lemma for `doubleGyreTraj`. -/
lemma doubleGyreTraj_def (params : DoubleGyreParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreTraj params t₀ T n x₀ =
      trajectoryMatrixGlobal (doubleGyreBoxField params) t₀ T n x₀ := rfl

/-- Entrywise evaluation of `doubleGyreTraj`. -/
@[simp, grind =]
lemma doubleGyreTraj_apply (params : DoubleGyreParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) (i : Fin (n + 1)) :
    doubleGyreTraj params t₀ T n x₀ r i =
      doubleGyreFlow params t₀ x₀ (timeGrid t₀ T n i) r := rfl

/-- Column `i` of `doubleGyreTraj params t₀ T n x₀` equals `doubleGyreFlow params t₀ x₀`
at `timeGrid t₀ T n i`. -/
theorem doubleGyreTraj_col_eq (params : DoubleGyreParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) :
    trajectoryCol (doubleGyreTraj params t₀ T n x₀) i =
      doubleGyreFlow params t₀ x₀ (timeGrid t₀ T n i) := by
  rw [doubleGyreTraj_def, trajectoryMatrixGlobal_col_eq, doubleGyreFlow_apply, flowMapGlobal_apply]

/-- Initial column `0` of `doubleGyreTraj` equals `x₀`. -/
theorem doubleGyreTraj_col_zero (params : DoubleGyreParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    trajectoryCol (doubleGyreTraj params t₀ T n x₀) 0 = x₀ := by
  rw [doubleGyreTraj_def, trajectoryMatrixGlobal_col_zero]

/-- Every discrete trajectory column of `doubleGyreTraj` starting in `doubleGyreBox` remains in
`doubleGyreBox`. -/
theorem doubleGyreTraj_col_mem_box (params : DoubleGyreParams) (t₀ T : ℝ) (n : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreBox) (i : Fin (n + 1)) :
    trajectoryCol (doubleGyreTraj params t₀ T n x₀) i ∈ doubleGyreBox := by
  rw [doubleGyreTraj_col_eq]
  exact doubleGyreFlow_mem_box params t₀ hx₀ (timeGrid t₀ T n i)

/-- **Stepwise flow composition** along `timeGrid t₀ T n` for `doubleGyreTraj`. -/
theorem doubleGyreTraj_step_eq (params : DoubleGyreParams) (t₀ T : ℝ) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    doubleGyreFlow params (timeGrid t₀ T n i.castSucc)
        (trajectoryCol (doubleGyreTraj params t₀ T n x₀) i.castSucc)
        (timeGrid t₀ T n i.succ) =
      trajectoryCol (doubleGyreTraj params t₀ T n x₀) i.succ := by
  rw [doubleGyreTraj_col_eq, doubleGyreTraj_col_eq]
  exact doubleGyreFlow_comp params t₀ (timeGrid t₀ T n i.castSucc) (timeGrid t₀ T n i.succ) x₀

/-- **Grönwall FTLE upper bound** for the box-clamped double-gyre flow:
`ftleFlow (doubleGyreBoxField params) a b t₀ t x ≤ doubleGyreBoxLipConst params`. -/
theorem doubleGyre_ftle_le (params : DoubleGyreParams) {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (x : EuclideanSpace ℝ (Fin 2)) :
    ftleFlow (doubleGyreBoxField params) a b t₀ t x ≤ doubleGyreBoxLipConst params := by
  have h := ftleFlow_le_of_lipschitz ht₀ ht
    (continuous_doubleGyreBoxField params).continuousOn
    (fun τ _ ↦ lipschitz_doubleGyreBoxField params τ) x
  rwa [max_eq_left (doubleGyreBoxLipConst_nonneg params)] at h

/-- **End-to-end Double Gyre WCVE theorem**: for the standard benchmark parameters
`doubleGyreStdParams` (`A = 0.1`, `\omega = 2\pi / 10`, `\epsilon = 0.1`), two genuine trajectories
starting at distinct box corners `(0, 0)` and `(2, 1)` remain fixed in `doubleGyreBox`, generate
nondegenerate MAD and SD dispersions and WCVE scales, satisfy strict inequality
`wcveMAD < wcveSD`, exhibit constant `pointWCVEMAD` and `pointWCVESD` across the cluster, and
satisfy Lloyd WCSS descent (`lloydEnergy_step_le`) and adaptive upsampling monotonicity
(`adaptiveWCSS_le_pred`) on `doubleGyreTraj`. -/
theorem doubleGyreStd_wcve_nondegenerate_and_bounds (t₀ T : ℝ) (n : ℕ) :
    let p₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1]
    let X : Fin 2 → Matrix (Fin 2) (Fin (n + 1)) ℝ :=
      fun j ↦ if j = 0 then doubleGyreTraj doubleGyreStdParams t₀ T n p₀
        else doubleGyreTraj doubleGyreStdParams t₀ T n p₁
    let assign : Fin 2 → Fin 1 := fun _ ↦ 0
    (∀ j i, trajectoryCol (X j) i ∈ doubleGyreBox) ∧
      (∀ i, trajectoryCol (X 0) i = p₀ ∧ trajectoryCol (X 1) i = p₁) ∧
      0 < clusterMAD (clusterSet assign 0) X ∧
      0 < clusterSD (clusterSet assign 0) X ∧
      0 < wcveMADScale n (clusterSet assign 0) X ∧
      0 < wcveSDScale n (clusterSet assign 0) X ∧
      wcveMAD n (clusterSet assign 0) X < wcveSD n (clusterSet assign 0) X ∧
      pointWCVEMAD n X assign 0 = pointWCVEMAD n X assign 1 ∧
      pointWCVESD n X assign 0 = pointWCVESD n X assign 1 ∧
      lloydEnergy X (lloydStep X assign) ≤ lloydEnergy X assign ∧
      ∀ r : ℕ, 1 ≤ r → adaptiveWCSS r assign X ≤ adaptiveWCSS (r - 1) assign X := by
  dsimp only
  let p₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1]
  let X : Fin 2 → Matrix (Fin 2) (Fin (n + 1)) ℝ :=
    fun j ↦ if j = 0 then doubleGyreTraj doubleGyreStdParams t₀ T n p₀
      else doubleGyreTraj doubleGyreStdParams t₀ T n p₁
  let assign : Fin 2 → Fin 1 := fun _ ↦ 0
  have hp₀_box : p₀ ∈ doubleGyreBox := by
    rw [mem_doubleGyreBox_iff]
    simp only [p₀]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hp₁_box : p₁ ∈ doubleGyreBox := by
    rw [mem_doubleGyreBox_iff]
    simp only [p₁]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hcol_box : ∀ j i, trajectoryCol (X j) i ∈ doubleGyreBox := fun j i ↦ by
    fin_cases j
    · simpa [X] using doubleGyreTraj_col_mem_box doubleGyreStdParams t₀ T n hp₀_box i
    · simpa [X] using doubleGyreTraj_col_mem_box doubleGyreStdParams t₀ T n hp₁_box i
  have hcol_fixed : ∀ i, trajectoryCol (X 0) i = p₀ ∧ trajectoryCol (X 1) i = p₁ := fun i ↦ by
    refine ⟨?_, ?_⟩
    · simp only [X, ↓reduceIte, doubleGyreTraj_col_eq]
      exact doubleGyreFlow_corner_eq doubleGyreStdParams t₀ (timeGrid t₀ T n i)
        (Or.inl rfl) (Or.inl rfl)
    · simp only [X, one_ne_zero, ↓reduceIte, doubleGyreTraj_col_eq]
      exact doubleGyreFlow_corner_eq doubleGyreStdParams t₀ (timeGrid t₀ T n i)
        (Or.inr rfl) (Or.inr rfl)
  have hne : X 0 ≠ X 1 := by
    intro heq
    have h0 := congrArg (fun M ↦ M 0 0) heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hcol_fixed 0).1
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hcol_fixed 0).2
    rw [trajectoryCol_apply] at hc hc1
    rw [h0] at hc
    rw [hc1] at hc
    norm_num [p₀, p₁] at hc
  have hmem0 : (0 : Fin 2) ∈ clusterSet assign 0 := (mem_clusterSet_iff assign 0 0).mpr rfl
  have hmem1 : (1 : Fin 2) ∈ clusterSet assign 0 := (mem_clusterSet_iff assign 0 1).mpr rfl
  have hex : ∃ j₁ ∈ clusterSet assign 0, ∃ j₂ ∈ clusterSet assign 0, X j₁ ≠ X j₂ :=
    ⟨0, hmem0, 1, hmem1, hne⟩
  have hmad_pos : 0 < clusterMAD (clusterSet assign 0) X :=
    (clusterMAD_pos_iff (clusterSet assign 0) X).mpr hex
  have hsd_pos : 0 < clusterSD (clusterSet assign 0) X :=
    (clusterSD_pos_iff (clusterSet assign 0) X).mpr hex
  have hmad_scale : 0 < wcveMADScale n (clusterSet assign 0) X :=
    (wcveMADScale_pos_iff n (clusterSet assign 0) X).mpr hex
  have hsd_scale : 0 < wcveSDScale n (clusterSet assign 0) X :=
    (wcveSDScale_pos_iff n (clusterSet assign 0) X).mpr hex
  have hlt : wcveMAD n (clusterSet assign 0) X < wcveSD n (clusterSet assign 0) X :=
    wcveMAD_lt_wcveSD n hmad_pos
  have hconst_mad : pointWCVEMAD n X assign 0 = pointWCVEMAD n X assign 1 :=
    pointWCVEMAD_eq_of_assign_eq n X assign rfl
  have hconst_sd : pointWCVESD n X assign 0 = pointWCVESD n X assign 1 :=
    pointWCVESD_eq_of_assign_eq n X assign rfl
  have hlloyd : lloydEnergy X (lloydStep X assign) ≤ lloydEnergy X assign :=
    lloydEnergy_step_le X assign
  have hadapt : ∀ r : ℕ, 1 ≤ r → adaptiveWCSS r assign X ≤ adaptiveWCSS (r - 1) assign X :=
    fun r hr ↦ adaptiveWCSS_le_pred hr assign X
  exact ⟨hcol_box, hcol_fixed, hmad_pos, hsd_pos, hmad_scale, hsd_scale, hlt,
    hconst_mad, hconst_sd, hlloyd, hadapt⟩

/-- **Benchmark complexity bounds** on the `513 × 257 = 131841` grid (`d = 2`):
1. For any `n ≥ 1`, WCVE evaluation cost `wcveClusterEvalOps 2 n assign` is bounded independently
   of `k` by `wcveEvalOps 2 n 131841 ≤ 32 * n * 131841`.
2. For `T = 15`, `\Delta t = 0.1` (`n = 150`), the *on-the-fly-1*, *on-the-fly-5*, and
   *on-the-fly-10* operation counts (`\alpha = 1, 5, 10`, `m = 150, 30, 15`) satisfy the
   `O(M k d n^2 / \alpha)` upper bounds and strict batch speedup
   `onTheFlyOps ... 10 15 < onTheFlyOps ... 5 30 < onTheFlyOps ... 1 150`. -/
theorem doubleGyre_benchmark_complexity {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (assign : Fin 131841 → Fin k) :
    wcveClusterEvalOps 2 n assign ≤ wcveEvalOps 2 n 131841 ∧
      wcveEvalOps 2 n 131841 ≤ 32 * n * 131841 ∧
      (onTheFlyOps 131841 k 2 1 150 : ℝ) ≤ (131841 : ℝ) * k * 2 * (150 : ℝ) ^ 2 ∧
      (onTheFlyOps 131841 k 2 5 30 : ℝ) ≤ (131841 : ℝ) * k * 2 * ((150 : ℝ) ^ 2 / 5) ∧
      (onTheFlyOps 131841 k 2 10 15 : ℝ) ≤ (131841 : ℝ) * k * 2 * ((150 : ℝ) ^ 2 / 10) ∧
      onTheFlyOps 131841 k 2 10 15 < onTheFlyOps 131841 k 2 5 30 ∧
      onTheFlyOps 131841 k 2 5 30 < onTheFlyOps 131841 k 2 1 150 := by
  have h1 : wcveClusterEvalOps 2 n assign ≤ wcveEvalOps 2 n 131841 :=
    wcveClusterEvalOps_le_wcveEvalOps 2 n assign
  have h2 : wcveEvalOps 2 n 131841 ≤ 32 * n * 131841 := by
    simpa only [show 16 * 2 * n * 131841 = 32 * n * 131841 by ring] using
      wcveEvalOps_le (M := 131841) (by decide : 1 ≤ 2) hn
  have hf1 : (onTheFlyOps 131841 k 2 1 150 : ℝ) ≤ (131841 : ℝ) * k * 2 * (150 : ℝ) ^ 2 :=
    onTheFlyOne_ops_le 131841 k 2 (by decide : 1 ≤ 150)
  have hf5 : (onTheFlyOps 131841 k 2 5 30 : ℝ) ≤
      (131841 : ℝ) * k * 2 * ((150 : ℝ) ^ 2 / 5) :=
    onTheFlyOps_real_le (by decide : 1 ≤ 5) (by decide : 1 ≤ 30) (by decide : 150 = 30 * 5)
  have hf10 : (onTheFlyOps 131841 k 2 10 15 : ℝ) ≤
      (131841 : ℝ) * k * 2 * ((150 : ℝ) ^ 2 / 10) :=
    onTheFlyOps_real_le (by decide : 1 ≤ 10) (by decide : 1 ≤ 15) (by decide : 150 = 15 * 10)
  have hcmp1 : onTheFlyOps 131841 k 2 10 15 < onTheFlyOps 131841 k 2 5 30 := by
    rw [onTheFlyOps_eq, onTheFlyOps_eq, mul_assoc (131841 * k * 2), mul_assoc (131841 * k * 2)]
    exact Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  have hcmp2 : onTheFlyOps 131841 k 2 5 30 < onTheFlyOps 131841 k 2 1 150 := by
    rw [onTheFlyOps_eq, onTheFlyOps_eq, mul_assoc (131841 * k * 2), mul_assoc (131841 * k * 2)]
    exact Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  exact ⟨h1, h2, hf1, hf5, hf10, hcmp1, hcmp2⟩

end BenchmarkAndConnections

end Papers.arxiv_2212_12647
