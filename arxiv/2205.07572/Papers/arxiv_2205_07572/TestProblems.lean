module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donna Calhoun, Erik Chudzik, Christiane
   Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement",
   arXiv:2205.07572, https://arxiv.org/abs/2205.07572, DOI:
   https://doi.org/10.1007/s10915-023-02106-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07572.ScalarEquations
public import Papers.arxiv_2205_07572.Acoustics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Benchmark Test Problems for the Adaptive Cartesian Grid Active Flux Method

Formalization of the benchmark test problems and analytical properties from Section 4
(`Numerical results`) of Calhoun, Chudzik, and Helzel, "The Cartesian Grid Active Flux Method with
Adaptive Mesh Refinement" (`arXiv:2205.07572v2`), using the canonical `ℝ × ℝ → ℝ` and
`ℝ → ℝ → ℝ → ℝ` function spaces from `ScalarEquations` and `Acoustics`:

1. **Advection benchmark**:
   - The smooth hyperbolic-tangent step `advectionStepH` and circular ring initial datum
     `advectionTestInit`, proven to take values in `[0, 1]` (and `(0, 1)` for `r₀ > 0`), to be
     continuous everywhere on `ℝ × ℝ` and `C^n` away from `(x₀, y₀)`, and to satisfy the 2D
     linear advection PDE `dt q + a * dx q + b * dy q = 0` along the traveling-wave evolution
     `advectionTestSol` away from the center characteristic `(x₀ + a * t, y₀ + b * t)`.
2. **Swirl and Burgers initial data**:
   - Smooth two-Gaussian swirl initial condition `swirlSmoothInit` with positivity, tight upper
     bound `1 + exp(-25 / 4) < 2`, peak values, boundary symmetry, and `C^n` smoothness.
   - Periodic Burgers test initial condition `burgersTestInit` with exact range `[-0.9, 1.1]`,
     sign-change extrema `1.1 > 0` and `-0.9 < 0` on `[0, 1] × [0, 1]`, and zero-crossing witness.
3. **Lukacova et al. exact acoustic solution (Section 4.5.1)**:
   - Exact time-dependent pressure and velocity fields `lukacovaPressure`, `lukacovaVelX`, and
     `lukacovaVelY`, matching initial data `(p₀, 0, 0)`, zero vorticity, `C^n` regularity,
     satisfaction of `IsAcousticSol2D c` for `c ≠ 0`, and spatial/temporal periodicity.
4. **High-frequency acoustics & stationary vortex (Eq. (32), Section 4.6)**:
   - High-frequency radially oscillatory acoustic initial pressure `highFreqAcousticInit` with
     bounds in `[1, 3]`, global continuity, and `C^n` smoothness away from `(0, 0)`.
   - Stationary vortex speed profile `vortexProfile` and velocity `(vortexVelX, vortexVelY)`,
     global continuity on `ℝ × ℝ`, Euclidean norm identity `√(u² + v²) = vortexProfile r`,
     vanishing divergence `div2D vortexVelX vortexVelY = 0` and local stationary acoustic
     equilibrium on each smooth annulus (`0 < r < 0.2`, `0.2 < r < 0.4`, `0.4 < r`), and nonzero
     piecewise vorticity (`10` on `0 < r < 0.2` and `2 / r - 10` on `0.2 < r < 0.4`).

## Main declarations

- Advection benchmark: `advectionStepH`, `advectionTestInit`, `advectionTestSol`,
  `advectionTestInit_mem_Icc`, `contDiffAt_advectionTestInit`, `advectionTestSol_pde_away`.
- Swirl & Burgers: `swirlSmoothInit`, `swirlSmoothInit_mem_Ioo`, `swirlSmoothInit_le_tight`,
  `burgersTestInit`, `burgersTestInit_mem_Icc`, `burgersTestInit_sign_change_witnesses`.
- Lukacova exact solution: `lukacovaInitPressure`, `lukacovaPressure`, `lukacovaVelX`,
  `lukacovaVelY`, `lukacova_initial_values`, `lukacova_vorticity_eq_zero`,
  `isAcousticSol2D_lukacova`.
- High-frequency acoustics & stationary vortex: `highFreqAcousticInit`,
  `highFreqAcousticInit_mem_Icc`, `vortexProfile`, `vortexVelX`, `vortexVelY`,
  `continuous_vortexVelX`, `continuous_vortexVelY`, `vortexVel_norm`,
  `div2D_vortexVel_eq_zero_of_annulus`, `vortex_local_stationary_acoustic_equilibrium`,
  `vorticity2D_vortexVel_inner`, `vorticity2D_vortexVel_middle`, `vorticity2D_vortexVel_outer`.

## Source correspondence

- `af_amr.tex`:
  - Section 4.1: `advectionStepH`,
    `advectionTestInit`, `advectionTestSol`.
  - Section 4.3: `swirlSmoothInit`.
  - Section 4.4: `burgersTestInit`.
  - Section 4.5.1 (lines 980–997): `lukacovaInitPressure`, `lukacovaPressure`, `lukacovaVelX`,
    `lukacovaVelY`, `isAcousticSol2D_lukacova`.
  - Section 4.5.2: `highFreqAcousticInit`.
  - Section 4.6 (lines 1081–1090): `vortexProfile`, `vortexVelX`, `vortexVelY`,
    `vortex_local_stationary_acoustic_equilibrium`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07572

open scoped ContDiff

/-! ### Private Calculus and Radial Helpers -/

section Helpers

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hd.congr_deriv ?_
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hne]
  linarith

private lemma strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  positivity

private lemma contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have heq : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma continuous_radiusSq (x₀ y₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) := by
  fun_prop

private lemma continuous_radius (x₀ y₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) :=
  (continuous_radiusSq x₀ y₀).sqrt

private lemma radiusSq_pos_of_ne {x₀ y₀ x y : ℝ} (hxy : (x, y) ≠ (x₀, y₀)) :
    0 < (x - x₀) ^ 2 + (y - y₀) ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : (x - x₀) ^ 2 + (y - y₀) ^ 2 = 0 :=
    le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hx : x - x₀ = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (y - y₀)]) (sq_nonneg _))
  have hy : y - y₀ = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (x - x₀)]) (sq_nonneg _))
  exact hxy (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))

private lemma contDiffAt_radius {x₀ y₀ x y : ℝ} (hxy : (x, y) ≠ (x₀, y₀))
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) (x, y) := by
  have hsq : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) :=
    ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)
  exact hsq.contDiffAt.sqrt (radiusSq_pos_of_ne hxy).ne'

private lemma radius_pos_of_ne_zero {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    0 < Real.sqrt (x ^ 2 + y ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  simpa using radiusSq_pos_of_ne (x₀ := 0) (y₀ := 0) hxy

private lemma hasDerivAt_radius_x {x y : ℝ} (hr : 0 < Real.sqrt (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun s ↦ Real.sqrt (s ^ 2 + y ^ 2)) (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x ^ 2 + y ^ 2 = 0 := le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [h0, Real.sqrt_zero] at hr
    exact lt_irrefl 0 hr
  have hinner : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2) (2 * x) x := by
    simpa [two_mul, pow_one] using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp x hinner
  refine hsqrt.congr_deriv ?_
  have hrne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := hr.ne'
  field_simp [hrne]

private lemma hasDerivAt_radius_y {x y : ℝ} (hr : 0 < Real.sqrt (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun s ↦ Real.sqrt (x ^ 2 + s ^ 2)) (y / Real.sqrt (x ^ 2 + y ^ 2)) y := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x ^ 2 + y ^ 2 = 0 := le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [h0, Real.sqrt_zero] at hr
    exact lt_irrefl 0 hr
  have hinner : HasDerivAt (fun s : ℝ ↦ x ^ 2 + s ^ 2) (2 * y) y := by
    simpa [two_mul, pow_one] using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp y hinner
  refine hsqrt.congr_deriv ?_
  have hrne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := hr.ne'
  field_simp [hrne]

end Helpers

/-! ### 1. Section 4.1: Convergence Study for Advection -/

section AdvectionBenchmark

/-- Smooth hyperbolic-tangent step profile $H(r) = (\tanh(r / 0.02) + 1) / 2$ used in the
circular advection test initial condition. -/
noncomputable def advectionStepH (r : ℝ) : ℝ :=
  (Real.tanh (r / 0.02) + 1) / 2

theorem advectionStepH_def (r : ℝ) :
    advectionStepH r = (Real.tanh (r / 0.02) + 1) / 2 := by rfl

@[simp]
theorem advectionStepH_zero : advectionStepH 0 = 1 / 2 := by
  simp [advectionStepH_def]

theorem advectionStepH_neg_add (r : ℝ) :
    advectionStepH (-r) + advectionStepH r = 1 := by
  rw [advectionStepH_def, advectionStepH_def, neg_div, Real.tanh_neg]
  ring

/-- `advectionStepH` takes values strictly inside `(0, 1)`. -/
theorem advectionStepH_mem_Ioo (r : ℝ) : advectionStepH r ∈ Set.Ioo 0 1 := by
  have h1 := Real.neg_one_lt_tanh (r / 0.02)
  have h2 := Real.tanh_lt_one (r / 0.02)
  rw [Set.mem_Ioo, advectionStepH_def]
  constructor <;> linarith

theorem advectionStepH_mem_Icc (r : ℝ) : advectionStepH r ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (advectionStepH_mem_Ioo r)

/-- `advectionStepH` is strictly increasing on `ℝ`. -/
theorem strictMono_advectionStepH : StrictMono advectionStepH := by
  intro a b hab
  rw [advectionStepH_def, advectionStepH_def]
  have hdiv : a / (0.02 : ℝ) < b / (0.02 : ℝ) := div_lt_div_of_pos_right hab (by norm_num)
  linarith [strictMono_tanh hdiv]

/-- `advectionStepH` is $C^n$ smooth on `ℝ` for every smoothness order `n`. -/
theorem contDiff_advectionStepH (n : WithTop ℕ∞) : ContDiff ℝ n advectionStepH := by
  unfold advectionStepH
  exact ((contDiff_tanh.comp (contDiff_id.div_const 0.02)).add contDiff_const).div_const 2

/-- Circular ring initial condition $q(x, y, 0) = H(r(x, y) + r_0) - H(r(x, y) - r_0)$ with
$r(x, y) = \sqrt{(x - x_0)^2 + (y - y_0)^2}$ for the 2D advection convergence study. -/
noncomputable def advectionTestInit (x₀ y₀ r₀ x y : ℝ) : ℝ :=
  advectionStepH (Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2) + r₀) -
    advectionStepH (Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2) - r₀)

theorem advectionTestInit_def (x₀ y₀ r₀ x y : ℝ) :
    advectionTestInit x₀ y₀ r₀ x y =
      advectionStepH (Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2) + r₀) -
        advectionStepH (Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2) - r₀) := by rfl

@[simp]
theorem advectionTestInit_center (x₀ y₀ r₀ : ℝ) :
    advectionTestInit x₀ y₀ r₀ x₀ y₀ = Real.tanh (r₀ / 0.02) := by
  rw [advectionTestInit_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_zero, zero_add, zero_sub]
  rw [advectionStepH_def, advectionStepH_def, neg_div, Real.tanh_neg]
  ring

/-- For `r₀ ≥ 0`, `advectionTestInit` stays inside `[0, 1]` everywhere on `ℝ × ℝ`. -/
theorem advectionTestInit_mem_Icc {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (x₀ y₀ x y : ℝ) :
    advectionTestInit x₀ y₀ r₀ x y ∈ Set.Icc 0 1 := by
  let r := Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)
  have hle : r - r₀ ≤ r + r₀ := by linarith
  have h1 : advectionStepH (r - r₀) ≤ advectionStepH (r + r₀) :=
    strictMono_advectionStepH.monotone hle
  have hhi := advectionStepH_mem_Ioo (r + r₀)
  have hlo := advectionStepH_mem_Ioo (r - r₀)
  rw [Set.mem_Icc, advectionTestInit_def]
  exact ⟨by linarith, by linarith [hhi.2, hlo.1]⟩

/-- For `r₀ > 0`, `advectionTestInit` lies strictly inside `(0, 1)`. -/
theorem advectionTestInit_mem_Ioo {r₀ : ℝ} (hr₀ : 0 < r₀) (x₀ y₀ x y : ℝ) :
    advectionTestInit x₀ y₀ r₀ x y ∈ Set.Ioo 0 1 := by
  let r := Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)
  have hlt : r - r₀ < r + r₀ := by linarith
  have h1 : advectionStepH (r - r₀) < advectionStepH (r + r₀) :=
    strictMono_advectionStepH hlt
  have hhi := advectionStepH_mem_Ioo (r + r₀)
  have hlo := advectionStepH_mem_Ioo (r - r₀)
  rw [Set.mem_Ioo, advectionTestInit_def]
  exact ⟨by linarith, by linarith [hhi.2, hlo.1]⟩

/-- `advectionTestInit` is continuous everywhere on `ℝ × ℝ`, including at the center `(x₀, y₀)`. -/
theorem continuous_advectionTestInit (x₀ y₀ r₀ : ℝ) :
    Continuous (Function.uncurry (advectionTestInit x₀ y₀ r₀)) := by
  have hfun : Function.uncurry (advectionTestInit x₀ y₀ r₀) =
      fun p : ℝ × ℝ ↦
        advectionStepH (Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) + r₀) -
          advectionStepH (Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) - r₀) := by rfl
  rw [hfun]
  have hH : Continuous advectionStepH := (contDiff_advectionStepH 0).continuous
  have hr := continuous_radius x₀ y₀
  exact (hH.comp (hr.add continuous_const)).sub (hH.comp (hr.sub continuous_const))

/-- Away from `(x₀, y₀)`, `advectionTestInit` is $C^n$ smooth for every order `n`. -/
theorem contDiffAt_advectionTestInit {x₀ y₀ x y : ℝ} (r₀ : ℝ) (hxy : (x, y) ≠ (x₀, y₀))
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (Function.uncurry (advectionTestInit x₀ y₀ r₀)) (x, y) := by
  have hfun : Function.uncurry (advectionTestInit x₀ y₀ r₀) =
      fun p : ℝ × ℝ ↦
        advectionStepH (Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) + r₀) -
          advectionStepH (Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) - r₀) := by rfl
  rw [hfun]
  have hr : ContDiffAt ℝ n
      (fun p : ℝ × ℝ ↦ Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) (x, y) :=
    contDiffAt_radius hxy
  exact ((contDiff_advectionStepH n).contDiffAt.comp (x, y) (hr.add contDiffAt_const)).sub
    ((contDiff_advectionStepH n).contDiffAt.comp (x, y) (hr.sub contDiffAt_const))

/-- `advectionTestInit` is $C^n$ smooth on `ℝ × ℝ \ {(x₀, y₀)}`. -/
theorem contDiffOn_advectionTestInit (x₀ y₀ r₀ : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (Function.uncurry (advectionTestInit x₀ y₀ r₀)) {p : ℝ × ℝ | p ≠ (x₀, y₀)} :=
  fun _ hp ↦ (contDiffAt_advectionTestInit r₀ hp n).contDiffWithinAt

/-- Exact traveling-wave solution $q(x, y, t) = q_0(x - a t, y - b t)$ generated by
`advectionTestInit`. -/
noncomputable def advectionTestSol (a b x₀ y₀ r₀ x y t : ℝ) : ℝ :=
  advectionTestInit x₀ y₀ r₀ (x - a * t) (y - b * t)

theorem advectionTestSol_def (a b x₀ y₀ r₀ x y t : ℝ) :
    advectionTestSol a b x₀ y₀ r₀ x y t =
      advectionTestInit x₀ y₀ r₀ (x - a * t) (y - b * t) := by rfl

@[simp]
theorem advectionTestSol_zero_time (a b x₀ y₀ r₀ x y : ℝ) :
    advectionTestSol a b x₀ y₀ r₀ x y 0 = advectionTestInit x₀ y₀ r₀ x y := by
  simp [advectionTestSol_def]

theorem advectionTestSol_mem_Icc {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (a b x₀ y₀ x y t : ℝ) :
    advectionTestSol a b x₀ y₀ r₀ x y t ∈ Set.Icc 0 1 :=
  advectionTestInit_mem_Icc hr₀ x₀ y₀ (x - a * t) (y - b * t)

/-- Away from the center characteristic `(x₀ + a * t, y₀ + b * t)`, `advectionTestSol` is
locally $C^n$ smooth in `(x, y, t)`. -/
theorem contDiffAt_advectionTestSol_away {a b x₀ y₀ r₀ x y t : ℝ}
    (hchar : (x - a * t, y - b * t) ≠ (x₀, y₀)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ advectionTestSol a b x₀ y₀ r₀ p.1 p.2.1 p.2.2)
      (x, y, t) := by
  let shift : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - a * p.2.2, p.2.1 - b * p.2.2)
  have hshift : ContDiffAt ℝ n shift (x, y, t) := by
    have hs : ContDiff ℝ n shift :=
      (contDiff_fst.sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).prodMk
        ((contDiff_fst.comp contDiff_snd).sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
    exact hs.contDiffAt
  exact (contDiffAt_advectionTestInit r₀ hchar n).comp (x, y, t) hshift

/-- Away from the center characteristic `(x - a * t, y - b * t) ≠ (x₀, y₀)`, `advectionTestSol`
satisfies the 2D linear advection PDE $\partial_t q + a \partial_x q + b \partial_y q = 0$. -/
theorem advectionTestSol_pde_away {a b x₀ y₀ r₀ x y t : ℝ}
    (hchar : (x - a * t, y - b * t) ≠ (x₀, y₀)) :
    dt (advectionTestSol a b x₀ y₀ r₀) x y t +
      a * dx (advectionTestSol a b x₀ y₀ r₀) x y t +
      b * dy (advectionTestSol a b x₀ y₀ r₀) x y t = 0 := by
  let q₀ : ℝ × ℝ → ℝ := Function.uncurry (advectionTestInit x₀ y₀ r₀)
  have hdiff : DifferentiableAt ℝ q₀ (x - a * t, y - b * t) :=
    (contDiffAt_advectionTestInit r₀ hchar 1).differentiableAt one_ne_zero
  have hdt : HasDerivAt (fun s ↦ advectionTestSol a b x₀ y₀ r₀ x y s)
      ((-a) * partial₁ q₀ (x - a * t) (y - b * t) +
        (-b) * partial₂ q₀ (x - a * t) (y - b * t)) t := by
    have hx : HasDerivAt (fun s ↦ x - a * s) (-a) t := by
      simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul a)
    have hy : HasDerivAt (fun s ↦ y - b * s) (-b) t := by
      simpa using (hasDerivAt_const t y).fun_sub ((hasDerivAt_id t).const_mul b)
    exact hasDerivAt_comp_prod2 hdiff hx hy
  have hdx : HasDerivAt (fun s ↦ advectionTestSol a b x₀ y₀ r₀ s y t)
      (1 * partial₁ q₀ (x - a * t) (y - b * t) +
        0 * partial₂ q₀ (x - a * t) (y - b * t)) x := by
    have hx : HasDerivAt (fun s ↦ s - a * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (a * t)
    have hy : HasDerivAt (fun _ : ℝ ↦ y - b * t) 0 x := hasDerivAt_const x (y - b * t)
    exact hasDerivAt_comp_prod2 hdiff hx hy
  have hdy : HasDerivAt (fun s ↦ advectionTestSol a b x₀ y₀ r₀ x s t)
      (0 * partial₁ q₀ (x - a * t) (y - b * t) +
        1 * partial₂ q₀ (x - a * t) (y - b * t)) y := by
    have hx : HasDerivAt (fun _ : ℝ ↦ x - a * t) 0 y := hasDerivAt_const y (x - a * t)
    have hy : HasDerivAt (fun s ↦ s - b * t) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (b * t)
    exact hasDerivAt_comp_prod2 hdiff hx hy
  rw [dt_def, dx_def, dy_def, hdt.deriv, hdx.deriv, hdy.deriv]
  ring

/-- Benchmark specialization at $(x_0, y_0, r_0) = (0.5, 0.5, 0.15)$ and $(a, b) = (1, 0.5)$:
initial data lie in `(0, 1) ⊆ [0, 1]`, `advectionTestSol` solves the advection PDE away from
$(0.5 + t, 0.5 + 0.5 t)$, and the step ratio $\Delta t = 0.6 \Delta x$ gives Courant number
`0.6 ≤ 0.75` on square grids. -/
theorem advectionBenchmark_properties {x y t dxMesh : ℝ}
    (hchar : (x - 1 * t, y - 0.5 * t) ≠ ((0.5 : ℝ), (0.5 : ℝ))) (hdx : 0 < dxMesh) :
    advectionTestInit 0.5 0.5 0.15 x y ∈ Set.Icc 0 1 ∧
      (dt (advectionTestSol 1 0.5 0.5 0.5 0.15) x y t +
        1 * dx (advectionTestSol 1 0.5 0.5 0.5 0.15) x y t +
        0.5 * dy (advectionTestSol 1 0.5 0.5 0.5 0.15) x y t = 0) ∧
      advectionCfl 1 0.5 (0.6 * dxMesh) dxMesh dxMesh = (0.6 : ℝ) := by
  refine ⟨advectionTestInit_mem_Icc (by norm_num) 0.5 0.5 x y,
    advectionTestSol_pde_away hchar, ?_⟩
  rw [advectionCfl_def]
  have hdx0 : dxMesh ≠ 0 := hdx.ne'
  have h1 : |(1 : ℝ)| * (0.6 * dxMesh) / dxMesh = (0.6 : ℝ) := by
    rw [abs_one, one_mul, mul_div_cancel_right₀ _ hdx0]
  have h2 : |(0.5 : ℝ)| * (0.6 * dxMesh) / dxMesh = (0.3 : ℝ) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.5)]
    field_simp [hdx0]
    norm_num
  rw [h1, h2]
  norm_num

end AdvectionBenchmark

/-! ### 2. Sections 4.3 and 4.4: Swirl Flow and Burgers' Equation Initial Data -/

section SwirlAndBurgers

/-- Smooth two-Gaussian initial condition for the swirl flow convergence study:
$q(x, y, 0) = \exp(-100((x - 0.5)^2 + (y - 0.25)^2)) +
\exp(-100((x - 0.5)^2 + (y - 0.75)^2))$. -/
noncomputable def swirlSmoothInit (x y : ℝ) : ℝ :=
  Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.25) ^ 2)) +
    Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.75) ^ 2))

theorem swirlSmoothInit_def (x y : ℝ) :
    swirlSmoothInit x y =
      Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.25) ^ 2)) +
        Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.75) ^ 2)) := by rfl

/-- `swirlSmoothInit` is strictly positive everywhere on `ℝ × ℝ`. -/
theorem swirlSmoothInit_pos (x y : ℝ) : 0 < swirlSmoothInit x y := by
  rw [swirlSmoothInit_def]
  exact add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Tight uniform upper bound: since the two Gaussian centers `(0.5, 0.25)` and `(0.5, 0.75)` are
separated by `0.5`, every point `(x, y)` has distance at least `0.25` from at least one center, so
`swirlSmoothInit x y ≤ 1 + Real.exp (-25 / 4)`. -/
theorem swirlSmoothInit_le_tight (x y : ℝ) :
    swirlSmoothInit x y ≤ 1 + Real.exp (-25 / 4) := by
  rw [swirlSmoothInit_def]
  have h1_le : Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.25) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 0.5), sq_nonneg (y - 0.25)])
  have h2_le : Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.75) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 0.5), sq_nonneg (y - 0.75)])
  rcases le_total y 0.5 with hy | hy
  · have hfar : (-25 / 4 : ℝ) ≥ -100 * ((x - 0.5) ^ 2 + (y - 0.75) ^ 2) := by
      have hsq : (1 / 16 : ℝ) ≤ (y - 0.75) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x - 0.5)]
    have h2_far : Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.75) ^ 2)) ≤ Real.exp (-25 / 4) :=
      Real.exp_le_exp.mpr hfar
    linarith
  · have hfar : (-25 / 4 : ℝ) ≥ -100 * ((x - 0.5) ^ 2 + (y - 0.25) ^ 2) := by
      have hsq : (1 / 16 : ℝ) ≤ (y - 0.25) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x - 0.5)]
    have h1_far : Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.25) ^ 2)) ≤ Real.exp (-25 / 4) :=
      Real.exp_le_exp.mpr hfar
    linarith

theorem swirlSmoothInit_lt_two (x y : ℝ) : swirlSmoothInit x y < 2 := by
  have hexp : Real.exp (-25 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith [swirlSmoothInit_le_tight x y]

theorem swirlSmoothInit_mem_Ioo (x y : ℝ) : swirlSmoothInit x y ∈ Set.Ioo 0 2 :=
  ⟨swirlSmoothInit_pos x y, swirlSmoothInit_lt_two x y⟩

theorem swirlSmoothInit_mem_Icc (x y : ℝ) : swirlSmoothInit x y ∈ Set.Icc 0 2 :=
  Set.Ioo_subset_Icc_self (swirlSmoothInit_mem_Ioo x y)

theorem swirlSmoothInit_peaks :
    swirlSmoothInit 0.5 0.25 = 1 + Real.exp (-25) ∧
      swirlSmoothInit 0.5 0.75 = 1 + Real.exp (-25) ∧
      1 < swirlSmoothInit 0.5 0.25 := by
  have hp1 : swirlSmoothInit 0.5 0.25 = 1 + Real.exp (-25) := by
    rw [swirlSmoothInit_def]
    norm_num
  have hp2 : swirlSmoothInit 0.5 0.75 = 1 + Real.exp (-25) := by
    rw [swirlSmoothInit_def]
    norm_num
    ring
  refine ⟨hp1, hp2, ?_⟩
  rw [hp1]
  linarith [Real.exp_pos (-25 : ℝ)]

theorem swirlSmoothInit_symm_x (x y : ℝ) :
    swirlSmoothInit (1 - x) y = swirlSmoothInit x y := by
  rw [swirlSmoothInit_def, swirlSmoothInit_def]
  have hx : ((1 - x) - 0.5) ^ 2 = (x - 0.5) ^ 2 := by ring
  rw [hx]

theorem swirlSmoothInit_symm_y (x y : ℝ) :
    swirlSmoothInit x (1 - y) = swirlSmoothInit x y := by
  rw [swirlSmoothInit_def, swirlSmoothInit_def]
  have hy1 : ((1 - y) - 0.25) ^ 2 = (y - 0.75) ^ 2 := by ring
  have hy2 : ((1 - y) - 0.75) ^ 2 = (y - 0.25) ^ 2 := by ring
  rw [hy1, hy2, add_comm]

theorem contDiff_swirlSmoothInit (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry swirlSmoothInit) := by
  have hfun : Function.uncurry swirlSmoothInit =
      fun p : ℝ × ℝ ↦
        Real.exp (-100 * ((p.1 - 0.5) ^ 2 + (p.2 - 0.25) ^ 2)) +
          Real.exp (-100 * ((p.1 - 0.5) ^ 2 + (p.2 - 0.75) ^ 2)) := by rfl
  rw [hfun]
  have he1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      Real.exp (-100 * ((p.1 - 0.5) ^ 2 + (p.2 - 0.25) ^ 2))) :=
    Real.contDiff_exp.comp (contDiff_const.mul
      (((contDiff_fst.sub contDiff_const).pow 2).add
        ((contDiff_snd.sub contDiff_const).pow 2)))
  have he2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      Real.exp (-100 * ((p.1 - 0.5) ^ 2 + (p.2 - 0.75) ^ 2))) :=
    Real.contDiff_exp.comp (contDiff_const.mul
      (((contDiff_fst.sub contDiff_const).pow 2).add
        ((contDiff_snd.sub contDiff_const).pow 2)))
  exact he1.add he2

/-- Smooth periodic initial condition $q(x, y, 0) = \sin(2 \pi x) \sin(2 \pi y) + 0.1$ for the
2D Burgers' equation test problem on $[0, 1] \times [0, 1]$. -/
noncomputable def burgersTestInit (x y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) + 0.1

theorem burgersTestInit_def (x y : ℝ) :
    burgersTestInit x y = Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) + 0.1 := by rfl

/-- `burgersTestInit` takes values in `[-0.9, 1.1]` everywhere on `ℝ × ℝ`. -/
theorem burgersTestInit_mem_Icc (x y : ℝ) :
    burgersTestInit x y ∈ Set.Icc (-0.9 : ℝ) 1.1 := by
  rw [Set.mem_Icc, burgersTestInit_def]
  have h1 : |Real.sin (2 * Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (2 * Real.pi * y)| ≤ 1 := Real.abs_sin_le_one _
  have hprod : |Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin (2 * Real.pi * x)), abs_nonneg (Real.sin (2 * Real.pi * y))]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hprod
  exact ⟨by linarith, by linarith⟩

theorem burgersTestInit_periodic_x (x y : ℝ) :
    burgersTestInit (x + 1) y = burgersTestInit x y := by
  rw [burgersTestInit_def, burgersTestInit_def]
  have hx : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [hx, Real.sin_add_two_pi]

theorem burgersTestInit_periodic_y (x y : ℝ) :
    burgersTestInit x (y + 1) = burgersTestInit x y := by
  rw [burgersTestInit_def, burgersTestInit_def]
  have hy : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [hy, Real.sin_add_two_pi]

theorem burgersTestInit_max_witness :
    (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      burgersTestInit (1 / 4) (1 / 4) = 1.1 ∧
      0 < burgersTestInit (1 / 4) (1 / 4) := by
  have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hval : burgersTestInit (1 / 4) (1 / 4) = 1.1 := by
    rw [burgersTestInit_def, hsin]
    norm_num
  exact ⟨hmem, hval, by linarith⟩

theorem burgersTestInit_min_witness :
    (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      burgersTestInit (1 / 4) (3 / 4) = -0.9 ∧
      burgersTestInit (1 / 4) (3 / 4) < 0 := by
  have h1 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsx : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsy : Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hval : burgersTestInit (1 / 4) (3 / 4) = -0.9 := by
    rw [burgersTestInit_def, hsx, hsy]
    norm_num
  exact ⟨h1, h2, hval, by linarith⟩

/-- Explicit zero-crossing witness on `[0, 1] × [0, 1]` for `burgersTestInit`. -/
theorem burgersTestInit_explicit_zero :
    let y₀ : ℝ := 1 / 2 + Real.arcsin 0.1 / (2 * Real.pi)
    y₀ ∈ Set.Icc (0 : ℝ) 1 ∧ burgersTestInit (1 / 4) y₀ = 0 := by
  intro y₀
  have ha0 : 0 ≤ Real.arcsin (0.1 : ℝ) := Real.arcsin_nonneg.mpr (by norm_num)
  have ha1 : Real.arcsin (0.1 : ℝ) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two 0.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv_nn : 0 ≤ Real.arcsin (0.1 : ℝ) / (2 * Real.pi) :=
    div_nonneg ha0 (by positivity)
  have hdiv_le : Real.arcsin (0.1 : ℝ) / (2 * Real.pi) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hmem : y₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [y₀]
    exact ⟨by linarith, by linarith⟩
  have hsx : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsy : Real.sin (2 * Real.pi * y₀) = -0.1 := by
    have harg : 2 * Real.pi * y₀ = Real.arcsin 0.1 + Real.pi := by
      dsimp [y₀]
      field_simp [hpi.ne']
      ring
    rw [harg, Real.sin_add_pi, Real.sin_arcsin (by norm_num) (by norm_num)]
  refine ⟨hmem, ?_⟩
  rw [burgersTestInit_def, hsx, hsy]
  norm_num

/-- Combined sign-change witness theorem for `burgersTestInit` on `[0, 1] × [0, 1]`: attainment
of the maximum `1.1 > 0`, attainment of the minimum `-0.9 < 0`, and existence of a zero in
`[0, 1] × [0, 1]`. -/
theorem burgersTestInit_sign_change_witnesses :
    (burgersTestInit (1 / 4) (1 / 4) = 1.1 ∧ 0 < burgersTestInit (1 / 4) (1 / 4)) ∧
      (burgersTestInit (1 / 4) (3 / 4) = -0.9 ∧ burgersTestInit (1 / 4) (3 / 4) < 0) ∧
      ∃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, burgersTestInit p.1 p.2 = 0 := by
  obtain ⟨_, hmax, hmax_pos⟩ := burgersTestInit_max_witness
  obtain ⟨_, _, hmin, hmin_neg⟩ := burgersTestInit_min_witness
  obtain ⟨hy₀, hz⟩ := burgersTestInit_explicit_zero
  exact ⟨⟨hmax, hmax_pos⟩, ⟨hmin, hmin_neg⟩,
    ⟨((1 / 4 : ℝ), 1 / 2 + Real.arcsin 0.1 / (2 * Real.pi)),
      ⟨⟨by norm_num, by norm_num⟩, hy₀⟩, hz⟩⟩

theorem contDiff_burgersTestInit (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry burgersTestInit) := by
  have hfun : Function.uncurry burgersTestInit =
      fun p : ℝ × ℝ ↦ Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2) + 0.1 := by rfl
  rw [hfun]
  have hfst : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hsnd : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have hsx := Real.contDiff_sin.comp ((contDiff_const (c := 2 * Real.pi)).mul hfst)
  have hsy := Real.contDiff_sin.comp ((contDiff_const (c := 2 * Real.pi)).mul hsnd)
  exact (hsx.mul hsy).add contDiff_const

end SwirlAndBurgers

/-! ### 3. Section 4.5.1: Lukacova et al. Exact Acoustic Solution -/

section LukacovaAcoustics

/-- Initial pressure profile $p(x, y, 0) = -\frac{1}{c}(\sin(2 \pi x) + \sin(2 \pi y))$ for the
Lukacova et al. acoustic benchmark. -/
noncomputable def lukacovaInitPressure (c x y : ℝ) : ℝ :=
  -(1 / c) * (Real.sin (2 * Real.pi * x) + Real.sin (2 * Real.pi * y))

/-- Exact pressure $p(x, y, t) = -\frac{1}{c}\cos(2\pi c t)(\sin(2\pi x) + \sin(2\pi y))$ for
the Lukacova et al. 2D acoustic test problem. -/
noncomputable def lukacovaPressure (c x y t : ℝ) : ℝ :=
  -(1 / c) * Real.cos (2 * Real.pi * c * t) *
    (Real.sin (2 * Real.pi * x) + Real.sin (2 * Real.pi * y))

/-- Exact $x$-velocity $u(x, y, t) = \frac{1}{c}\sin(2\pi c t)\cos(2\pi x)$ for the Lukacova et
al. 2D acoustic test problem. -/
noncomputable def lukacovaVelX (c x _y t : ℝ) : ℝ :=
  (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * x)

/-- Exact $y$-velocity $v(x, y, t) = \frac{1}{c}\sin(2\pi c t)\cos(2\pi y)$ for the Lukacova et
al. 2D acoustic test problem. -/
noncomputable def lukacovaVelY (c _x y t : ℝ) : ℝ :=
  (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * y)

theorem lukacovaInitPressure_def (c x y : ℝ) :
    lukacovaInitPressure c x y =
      -(1 / c) * (Real.sin (2 * Real.pi * x) + Real.sin (2 * Real.pi * y)) := by rfl

theorem lukacovaPressure_def (c x y t : ℝ) :
    lukacovaPressure c x y t =
      -(1 / c) * Real.cos (2 * Real.pi * c * t) *
        (Real.sin (2 * Real.pi * x) + Real.sin (2 * Real.pi * y)) := by rfl

theorem lukacovaVelX_def (c x y t : ℝ) :
    lukacovaVelX c x y t =
      (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * x) := by rfl

theorem lukacovaVelY_def (c x y t : ℝ) :
    lukacovaVelY c x y t =
      (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * y) := by rfl

/-- At `t = 0`, the Lukacova exact solution recovers `(p₀, 0, 0)`. -/
@[simp]
theorem lukacova_initial_values (c x y : ℝ) :
    lukacovaPressure c x y 0 = lukacovaInitPressure c x y ∧
      lukacovaVelX c x y 0 = 0 ∧
      lukacovaVelY c x y 0 = 0 := by
  simp [lukacovaPressure_def, lukacovaInitPressure_def, lukacovaVelX_def, lukacovaVelY_def]

/-- The Lukacova acoustic velocity field is irrotational (`vorticity2D' = 0`) everywhere. -/
theorem lukacova_vorticity_eq_zero (c x y t : ℝ) :
    vorticity2D' (lukacovaVelX c) (lukacovaVelY c) x y t = 0 := by
  rw [vorticity2D'_def, dx'_def, dy'_def]
  have hvx : (fun s ↦ lukacovaVelY c s y t) =
      fun _ ↦ (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * y) := by
    ext s; rfl
  have huy : (fun s ↦ lukacovaVelX c x s t) =
      fun _ ↦ (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * x) := by
    ext s; rfl
  rw [hvx, huy, deriv_const, deriv_const, sub_self]

/-- Joint $C^n$ regularity in `(x, y, t)` of the Lukacova exact acoustic fields. -/
theorem contDiff_lukacova (c : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ lukacovaPressure c q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ lukacovaVelX c q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ lukacovaVelY c q.1 q.2.1 q.2.2) := by
  have ht : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ 2 * Real.pi * c * q.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  have hx : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ 2 * Real.pi * q.1) :=
    contDiff_const.mul contDiff_fst
  have hy : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ 2 * Real.pi * q.2.1) :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_const.mul (Real.contDiff_cos.comp ht)).mul
      ((Real.contDiff_sin.comp hx).add (Real.contDiff_sin.comp hy))
  · exact (contDiff_const.mul (Real.contDiff_sin.comp ht)).mul (Real.contDiff_cos.comp hx)
  · exact (contDiff_const.mul (Real.contDiff_sin.comp ht)).mul (Real.contDiff_cos.comp hy)

/-- For any nonzero sound speed `c ≠ 0`, `(lukacovaPressure c, lukacovaVelX c, lukacovaVelY c)` is
an exact classical solution of `IsAcousticSol2D c`. -/
theorem isAcousticSol2D_lukacova {c : ℝ} (hc : c ≠ 0) :
    IsAcousticSol2D c (lukacovaPressure c) (lukacovaVelX c) (lukacovaVelY c) := by
  intro x y t
  have harg_t : HasDerivAt (fun s ↦ 2 * Real.pi * c * s) (2 * Real.pi * c) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * c)
  have harg_x : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have harg_y : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
  have hpt : HasDerivAt (fun s ↦ lukacovaPressure c x y s)
      (2 * Real.pi * Real.sin (2 * Real.pi * c * t) *
        (Real.sin (2 * Real.pi * x) + Real.sin (2 * Real.pi * y))) t := by
    have hc1 := ((Real.hasDerivAt_cos (2 * Real.pi * c * t)).comp t harg_t).const_mul (-(1 / c))
    have hc2 := hc1.mul_const (Real.sin (2 * Real.pi * x) + Real.sin (2 * Real.pi * y))
    refine hc2.congr_deriv ?_
    field_simp [hc]
  have hpx : HasDerivAt (fun s ↦ lukacovaPressure c s y t)
      (-(1 / c) * Real.cos (2 * Real.pi * c * t) * (2 * Real.pi * Real.cos (2 * Real.pi * x)))
      x := by
    have hs := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x harg_x).add_const
      (Real.sin (2 * Real.pi * y))
    have hc1 := hs.const_mul (-(1 / c) * Real.cos (2 * Real.pi * c * t))
    refine hc1.congr_deriv ?_
    ring
  have hpy : HasDerivAt (fun s ↦ lukacovaPressure c x s t)
      (-(1 / c) * Real.cos (2 * Real.pi * c * t) * (2 * Real.pi * Real.cos (2 * Real.pi * y)))
      y := by
    have hs := ((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y harg_y).const_add
      (Real.sin (2 * Real.pi * x))
    have hc1 := hs.const_mul (-(1 / c) * Real.cos (2 * Real.pi * c * t))
    refine hc1.congr_deriv ?_
    ring
  have hut : HasDerivAt (fun s ↦ lukacovaVelX c x y s)
      (2 * Real.pi * Real.cos (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * x)) t := by
    have hc1 := ((Real.hasDerivAt_sin (2 * Real.pi * c * t)).comp t harg_t).const_mul (1 / c)
    have hc2 := hc1.mul_const (Real.cos (2 * Real.pi * x))
    refine hc2.congr_deriv ?_
    field_simp [hc]
  have hux : HasDerivAt (fun s ↦ lukacovaVelX c s y t)
      ((1 / c) * Real.sin (2 * Real.pi * c * t) * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)))
      x := by
    have hs := (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x harg_x
    have hc1 := hs.const_mul ((1 / c) * Real.sin (2 * Real.pi * c * t))
    refine hc1.congr_deriv ?_
    ring
  have hvt : HasDerivAt (fun s ↦ lukacovaVelY c x y s)
      (2 * Real.pi * Real.cos (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * y)) t := by
    have hc1 := ((Real.hasDerivAt_sin (2 * Real.pi * c * t)).comp t harg_t).const_mul (1 / c)
    have hc2 := hc1.mul_const (Real.cos (2 * Real.pi * y))
    refine hc2.congr_deriv ?_
    field_simp [hc]
  have hvy : HasDerivAt (fun s ↦ lukacovaVelY c x s t)
      ((1 / c) * Real.sin (2 * Real.pi * c * t) * (-Real.sin (2 * Real.pi * y) * (2 * Real.pi)))
      y := by
    have hs := (Real.hasDerivAt_cos (2 * Real.pi * y)).comp y harg_y
    have hc1 := hs.const_mul ((1 / c) * Real.sin (2 * Real.pi * c * t))
    refine hc1.congr_deriv ?_
    ring
  simp_rw [dt'_def, dx'_def, dy'_def, hpt.deriv, hpx.deriv, hpy.deriv, hut.deriv, hux.deriv,
    hvt.deriv, hvy.deriv]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hc]; ring

/-- Second-order wave equations for the Lukacova exact pressure and velocity fields deduced from
`Acoustics`. -/
theorem lukacova_waveEq {c : ℝ} (hc : c ≠ 0) (x y t : ℝ) :
    dt' (dt' (lukacovaPressure c)) x y t -
        c ^ 2 * laplacian2D' (lukacovaPressure c) x y t = 0 ∧
      dt' (dt' (lukacovaVelX c)) x y t -
        c ^ 2 * laplacian2D' (lukacovaVelX c) x y t = 0 ∧
      dt' (dt' (lukacovaVelY c)) x y t -
        c ^ 2 * laplacian2D' (lukacovaVelY c) x y t = 0 := by
  obtain ⟨hp2, hu2, hv2⟩ := contDiff_lukacova c 2
  have hsol := isAcousticSol2D_lukacova hc
  have hp := isAcousticSol2D_pressure_waveEq hu2 hv2 hsol x y t
  have huv := isAcousticSol2D_vel_waveEq_of_const_vorticity hp2 hu2 hv2 hsol 0
    (lukacova_vorticity_eq_zero c) x y t
  exact ⟨hp, huv.1, huv.2⟩

/-- For `c = 1`, the Lukacova exact solution is `1`-periodic in time (and `2`-periodic on
`[-1, 1] × [-1, 1]`), recovering the initial data at `t = 1`. -/
theorem lukacova_unit_speed_t_one (x y : ℝ) :
    lukacovaPressure 1 x y 1 = lukacovaInitPressure 1 x y ∧
      lukacovaVelX 1 x y 1 = 0 ∧
      lukacovaVelY 1 x y 1 = 0 := by
  simp [lukacovaPressure_def, lukacovaInitPressure_def, lukacovaVelX_def, lukacovaVelY_def]

/-- Spatial `2`-periodicity of the Lukacova exact solution across `[-1, 1] × [-1, 1]`. -/
theorem lukacova_periodic_space (c x y t : ℝ) :
    (lukacovaPressure c (x + 2) y t = lukacovaPressure c x y t ∧
      lukacovaVelX c (x + 2) y t = lukacovaVelX c x y t ∧
      lukacovaVelY c (x + 2) y t = lukacovaVelY c x y t) ∧
    (lukacovaPressure c x (y + 2) t = lukacovaPressure c x y t ∧
      lukacovaVelX c x (y + 2) t = lukacovaVelX c x y t ∧
      lukacovaVelY c x (y + 2) t = lukacovaVelY c x y t) := by
  have hx : 2 * Real.pi * (x + 2) = (2 * Real.pi * x + 2 * Real.pi) + 2 * Real.pi := by ring
  have hy : 2 * Real.pi * (y + 2) = (2 * Real.pi * y + 2 * Real.pi) + 2 * Real.pi := by ring
  simp [lukacovaPressure_def, lukacovaVelX_def, lukacovaVelY_def, hx, hy,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

end LukacovaAcoustics

/-! ### 4. Sections 4.5.2 and 4.6: High-Frequency Acoustics and Stationary Vortex -/

section HighFreqAndVortex

/-- High-frequency radially oscillatory initial pressure
$p(x, y, 0) = 2 + \exp(-100(r(x, y) - 0.5)^2)\sin(100\,r(x, y))$ on $[-1.5, 1.5]^2$. -/
noncomputable def highFreqAcousticInit (x y : ℝ) : ℝ :=
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  2 + Real.exp (-100 * (r - 0.5) ^ 2) * Real.sin (100 * r)

theorem highFreqAcousticInit_def (x y : ℝ) :
    highFreqAcousticInit x y =
      2 + Real.exp (-100 * (Real.sqrt (x ^ 2 + y ^ 2) - 0.5) ^ 2) *
        Real.sin (100 * Real.sqrt (x ^ 2 + y ^ 2)) := by rfl

@[simp]
theorem highFreqAcousticInit_origin : highFreqAcousticInit 0 0 = 2 := by
  simp [highFreqAcousticInit_def]

/-- `highFreqAcousticInit` takes values in `[1, 3]` everywhere on `ℝ × ℝ`. -/
theorem highFreqAcousticInit_mem_Icc (x y : ℝ) :
    highFreqAcousticInit x y ∈ Set.Icc 1 3 := by
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hexp_pos : 0 < Real.exp (-100 * (r - 0.5) ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp (-100 * (r - 0.5) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (r - 0.5)])
  have hsin : |Real.sin (100 * r)| ≤ 1 := Real.abs_sin_le_one _
  have hprod : |Real.exp (-100 * (r - 0.5) ^ 2) * Real.sin (100 * r)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hexp_pos]
    nlinarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hprod
  rw [Set.mem_Icc, highFreqAcousticInit_def]
  exact ⟨by linarith, by linarith⟩

/-- `highFreqAcousticInit` is continuous everywhere on `ℝ × ℝ`. -/
theorem continuous_highFreqAcousticInit :
    Continuous (Function.uncurry highFreqAcousticInit) := by
  have hfun : Function.uncurry highFreqAcousticInit =
      fun p : ℝ × ℝ ↦
        2 + Real.exp (-100 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 0.5) ^ 2) *
          Real.sin (100 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by rfl
  rw [hfun]
  have hr : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    simpa using continuous_radius 0 0
  have he : Continuous (fun p : ℝ × ℝ ↦
      Real.exp (-100 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 0.5) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul ((hr.sub continuous_const).pow 2))
  have hs : Continuous (fun p : ℝ × ℝ ↦ Real.sin (100 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) :=
    Real.continuous_sin.comp (continuous_const.mul hr)
  exact continuous_const.add (he.mul hs)

/-- Away from the origin `(0, 0)`, `highFreqAcousticInit` is $C^n$ smooth for every order `n`. -/
theorem contDiffAt_highFreqAcousticInit {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (Function.uncurry highFreqAcousticInit) (x, y) := by
  have hfun : Function.uncurry highFreqAcousticInit =
      fun p : ℝ × ℝ ↦
        2 + Real.exp (-100 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 0.5) ^ 2) *
          Real.sin (100 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by rfl
  rw [hfun]
  have hr : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (x, y) := by
    simpa using contDiffAt_radius (x₀ := 0) (y₀ := 0) hxy (n := n)
  have he : ContDiffAt ℝ n
      (fun p : ℝ × ℝ ↦ Real.exp (-100 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 0.5) ^ 2)) (x, y) :=
    Real.contDiff_exp.contDiffAt.comp (x, y)
      (contDiffAt_const.mul ((hr.sub contDiffAt_const).pow 2))
  have hs : ContDiffAt ℝ n
      (fun p : ℝ × ℝ ↦ Real.sin (100 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) (x, y) :=
    Real.contDiff_sin.contDiffAt.comp (x, y) (contDiffAt_const.mul hr)
  exact contDiffAt_const.add (he.mul hs)

theorem contDiffOn_highFreqAcousticInit (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (Function.uncurry highFreqAcousticInit) {p : ℝ × ℝ | p ≠ (0, 0)} :=
  fun _ hp ↦ (contDiffAt_highFreqAcousticInit hp n).contDiffWithinAt

/-- Radial speed profile of the stationary vortex:
$5 r$ for $0 \le r \le 0.2$, $2 - 5 r$ for $0.2 < r \le 0.4$, and $0$ for $r > 0.4$ (guarded to $0$
for $r < 0$). -/
noncomputable def vortexProfile (r : ℝ) : ℝ :=
  if r < 0 then 0 else if r ≤ 0.2 then 5 * r else if r ≤ 0.4 then 2 - 5 * r else 0

theorem vortexProfile_def (r : ℝ) :
    vortexProfile r =
      if r < 0 then 0 else if r ≤ 0.2 then 5 * r else if r ≤ 0.4 then 2 - 5 * r else 0 := by rfl

theorem vortexProfile_inner {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 0.2) :
    vortexProfile r = 5 * r := by
  rw [vortexProfile_def]
  split_ifs <;> linarith

theorem vortexProfile_middle {r : ℝ} (hr1 : 0.2 < r) (hr2 : r ≤ 0.4) :
    vortexProfile r = 2 - 5 * r := by
  rw [vortexProfile_def]
  split_ifs <;> linarith

theorem vortexProfile_outer {r : ℝ} (hr2 : 0.4 < r) :
    vortexProfile r = 0 := by
  rw [vortexProfile_def]
  split_ifs <;> linarith

theorem vortexProfile_nonneg (r : ℝ) : 0 ≤ vortexProfile r := by
  rw [vortexProfile_def]
  split_ifs <;> linarith

theorem vortexProfile_le_one (r : ℝ) : vortexProfile r ≤ 1 := by
  rw [vortexProfile_def]
  split_ifs <;> linarith

/-- $x$-component of the stationary vortex velocity field $\vec{u} = (-\sin\phi, \cos\phi)^T
|\vec{u}(r)|$. -/
noncomputable def vortexVelX (x y : ℝ) : ℝ :=
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  if r = 0 then 0 else -(vortexProfile r / r) * y

/-- $y$-component of the stationary vortex velocity field $\vec{u} = (-\sin\phi, \cos\phi)^T
|\vec{u}(r)|$. -/
noncomputable def vortexVelY (x y : ℝ) : ℝ :=
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  if r = 0 then 0 else (vortexProfile r / r) * x

theorem vortexVelX_def (x y : ℝ) :
    vortexVelX x y =
      let r := Real.sqrt (x ^ 2 + y ^ 2)
      if r = 0 then 0 else -(vortexProfile r / r) * y := by rfl

theorem vortexVelY_def (x y : ℝ) :
    vortexVelY x y =
      let r := Real.sqrt (x ^ 2 + y ^ 2)
      if r = 0 then 0 else (vortexProfile r / r) * x := by rfl

@[simp]
theorem vortexVelX_zero : vortexVelX 0 0 = 0 := by
  simp [vortexVelX_def]

@[simp]
theorem vortexVelY_zero : vortexVelY 0 0 = 0 := by
  simp [vortexVelY_def]

theorem vortexVel_inner {x y : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2) ≤ 0.2) :
    vortexVelX x y = -5 * y ∧ vortexVelY x y = 5 * x := by
  by_cases h0 : Real.sqrt (x ^ 2 + y ^ 2) = 0
  · have hsum : x ^ 2 + y ^ 2 = 0 := by
      have hsq := congrArg (· ^ 2) h0
      rwa [Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y)), zero_pow (by norm_num)] at hsq
    have hx : x = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg y]) (sq_nonneg x))
    have hy : y = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg x]) (sq_nonneg y))
    subst hx hy
    simp
  · have hrpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hp := vortexProfile_inner hrpos.le hr
    rw [vortexVelX_def, vortexVelY_def]
    dsimp only
    split_ifs
    rw [hp]
    refine ⟨?_, ?_⟩ <;> field_simp [h0]

theorem vortexVel_middle {x y : ℝ}
    (hr1 : 0.2 < Real.sqrt (x ^ 2 + y ^ 2)) (hr2 : Real.sqrt (x ^ 2 + y ^ 2) ≤ 0.4) :
    vortexVelX x y = -(2 / Real.sqrt (x ^ 2 + y ^ 2) - 5) * y ∧
      vortexVelY x y = (2 / Real.sqrt (x ^ 2 + y ^ 2) - 5) * x := by
  have h0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (lt_trans (by norm_num) hr1).ne'
  have hp := vortexProfile_middle hr1 hr2
  rw [vortexVelX_def, vortexVelY_def]
  dsimp only
  split_ifs <;> try contradiction
  rw [hp]
  refine ⟨?_, ?_⟩ <;> field_simp [h0]

theorem vortexVel_outer {x y : ℝ} (hr : 0.4 < Real.sqrt (x ^ 2 + y ^ 2)) :
    vortexVelX x y = 0 ∧ vortexVelY x y = 0 := by
  have h0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (lt_trans (by norm_num) hr).ne'
  have hp := vortexProfile_outer hr
  rw [vortexVelX_def, vortexVelY_def]
  dsimp only
  split_ifs
  · simp
  · rw [hp]; simp

/-- Polar-coordinate representation matching $\vec{u} = (-\sin\phi, \cos\phi)^T\,v(r)$. -/
theorem vortexVel_polar {r φ : ℝ} (hr : 0 ≤ r) :
    vortexVelX (r * Real.cos φ) (r * Real.sin φ) = -Real.sin φ * vortexProfile r ∧
      vortexVelY (r * Real.cos φ) (r * Real.sin φ) = Real.cos φ * vortexProfile r := by
  have hr_eq : Real.sqrt ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by
    have hid : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq φ
      nlinarith
    rw [hid, Real.sqrt_sq hr]
  rw [vortexVelX_def, vortexVelY_def]
  dsimp only
  rw [hr_eq]
  by_cases h0 : r = 0
  · subst h0
    have hp0 : vortexProfile 0 = 0 := by rw [vortexProfile_inner le_rfl (by norm_num)]; norm_num
    simp [hp0]
  · split_ifs
    refine ⟨?_, ?_⟩ <;> field_simp [h0]

/-- Euclidean speed norm identity $\sqrt{u^2 + v^2} = \mathrm{vortexProfile}(r)$ everywhere on
`ℝ × ℝ`. -/
theorem vortexVel_norm (x y : ℝ) :
    Real.sqrt (vortexVelX x y ^ 2 + vortexVelY x y ^ 2) =
      vortexProfile (Real.sqrt (x ^ 2 + y ^ 2)) := by
  by_cases h0 : Real.sqrt (x ^ 2 + y ^ 2) = 0
  · have hsum : x ^ 2 + y ^ 2 = 0 := by
      have hsq := congrArg (· ^ 2) h0
      rwa [Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y)), zero_pow (by norm_num)] at hsq
    have hx : x = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg y]) (sq_nonneg x))
    have hy : y = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg x]) (sq_nonneg y))
    subst hx hy
    have hp0 : vortexProfile 0 = 0 := by rw [vortexProfile_inner le_rfl (by norm_num)]; norm_num
    simp [hp0]
  · have hr_sq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
    rw [vortexVelX_def, vortexVelY_def]
    dsimp only
    split_ifs
    have hsum :
        (-(vortexProfile (Real.sqrt (x ^ 2 + y ^ 2)) /
            Real.sqrt (x ^ 2 + y ^ 2)) * y) ^ 2 +
          (vortexProfile (Real.sqrt (x ^ 2 + y ^ 2)) /
            Real.sqrt (x ^ 2 + y ^ 2) * x) ^ 2 =
          vortexProfile (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
      field_simp [h0]
      nlinarith [hr_sq]
    rw [hsum, Real.sqrt_sq (vortexProfile_nonneg _)]

private noncomputable def vortexFactorAux (r : ℝ) : ℝ :=
  if r ≤ 0.2 then 5 else if r ≤ 0.4 then 2 / max r 0.2 - 5 else 0

private lemma continuous_vortexFactorAux : Continuous vortexFactorAux := by
  have hmid_cont : Continuous (fun r : ℝ ↦ 2 / max r 0.2 - 5) :=
    (continuous_const.div (continuous_id.max continuous_const) fun r ↦
      (lt_of_lt_of_le (by norm_num) (le_max_right r 0.2)).ne').sub continuous_const
  have htail : Continuous (fun r : ℝ ↦ if r ≤ 0.4 then 2 / max r 0.2 - 5 else 0) :=
    hmid_cont.if_le continuous_const continuous_id continuous_const fun r hr ↦ by
      rw [hr, max_eq_left (by norm_num)]
      norm_num
  exact continuous_const.if_le htail continuous_id continuous_const fun r hr ↦ by
    rw [hr]
    norm_num [max_self]

private lemma vortexVelX_eq_factor (x y : ℝ) :
    vortexVelX x y = vortexFactorAux (Real.sqrt (x ^ 2 + y ^ 2)) * (-y) := by
  rcases le_or_gt (Real.sqrt (x ^ 2 + y ^ 2)) 0.2 with hr1 | hr1
  · rw [(vortexVel_inner hr1).1, vortexFactorAux]
    split_ifs <;> [ring; linarith]
  · rcases le_or_gt (Real.sqrt (x ^ 2 + y ^ 2)) 0.4 with hr2 | hr2
    · rw [(vortexVel_middle hr1 hr2).1, vortexFactorAux]
      split_ifs <;> try linarith
      rw [max_eq_left hr1.le]
      ring
    · rw [(vortexVel_outer hr2).1, vortexFactorAux]
      split_ifs <;> [linarith; linarith; ring]

private lemma vortexVelY_eq_factor (x y : ℝ) :
    vortexVelY x y = vortexFactorAux (Real.sqrt (x ^ 2 + y ^ 2)) * x := by
  rcases le_or_gt (Real.sqrt (x ^ 2 + y ^ 2)) 0.2 with hr1 | hr1
  · rw [(vortexVel_inner hr1).2, vortexFactorAux]
    split_ifs <;> [ring; linarith]
  · rcases le_or_gt (Real.sqrt (x ^ 2 + y ^ 2)) 0.4 with hr2 | hr2
    · rw [(vortexVel_middle hr1 hr2).2, vortexFactorAux]
      split_ifs <;> try linarith
      rw [max_eq_left hr1.le]
    · rw [(vortexVel_outer hr2).2, vortexFactorAux]
      split_ifs <;> [linarith; linarith; ring]

/-- The stationary vortex $x$-velocity `vortexVelX` is continuous everywhere on `ℝ × ℝ`. -/
theorem continuous_vortexVelX : Continuous (Function.uncurry vortexVelX) := by
  have hfun : Function.uncurry vortexVelX =
      fun p : ℝ × ℝ ↦ vortexFactorAux (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * (-p.2) := by
    ext p; exact vortexVelX_eq_factor p.1 p.2
  rw [hfun]
  have hr : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    simpa using continuous_radius 0 0
  exact (continuous_vortexFactorAux.comp hr).mul continuous_snd.neg

/-- The stationary vortex $y$-velocity `vortexVelY` is continuous everywhere on `ℝ × ℝ`. -/
theorem continuous_vortexVelY : Continuous (Function.uncurry vortexVelY) := by
  have hfun : Function.uncurry vortexVelY =
      fun p : ℝ × ℝ ↦ vortexFactorAux (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * p.1 := by
    ext p; exact vortexVelY_eq_factor p.1 p.2
  rw [hfun]
  have hr : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    simpa using continuous_radius 0 0
  exact (continuous_vortexFactorAux.comp hr).mul continuous_fst

private lemma nhds_vortex_inner {x y : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2) < 0.2) :
    ∀ᶠ p : ℝ × ℝ in nhds (x, y),
      vortexVelX p.1 p.2 = -5 * p.2 ∧ vortexVelY p.1 p.2 = 5 * p.1 := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    simpa using continuous_radius 0 0
  have hopen : ∀ᶠ p : ℝ × ℝ in nhds (x, y), Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < 0.2 :=
    (isOpen_lt hcont continuous_const).mem_nhds hr
  exact hopen.mono fun p hp ↦ vortexVel_inner hp.le

private lemma nhds_vortex_middle {x y : ℝ}
    (hr1 : 0.2 < Real.sqrt (x ^ 2 + y ^ 2)) (hr2 : Real.sqrt (x ^ 2 + y ^ 2) < 0.4) :
    ∀ᶠ p : ℝ × ℝ in nhds (x, y),
      vortexVelX p.1 p.2 = -(2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 5) * p.2 ∧
        vortexVelY p.1 p.2 = (2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 5) * p.1 := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    simpa using continuous_radius 0 0
  have hopen1 : ∀ᶠ p : ℝ × ℝ in nhds (x, y), 0.2 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
    (isOpen_lt continuous_const hcont).mem_nhds hr1
  have hopen2 : ∀ᶠ p : ℝ × ℝ in nhds (x, y), Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < 0.4 :=
    (isOpen_lt hcont continuous_const).mem_nhds hr2
  exact (hopen1.and hopen2).mono fun p hp ↦ vortexVel_middle hp.1 hp.2.le

private lemma nhds_vortex_outer {x y : ℝ} (hr : 0.4 < Real.sqrt (x ^ 2 + y ^ 2)) :
    ∀ᶠ p : ℝ × ℝ in nhds (x, y), vortexVelX p.1 p.2 = 0 ∧ vortexVelY p.1 p.2 = 0 := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    simpa using continuous_radius 0 0
  have hopen : ∀ᶠ p : ℝ × ℝ in nhds (x, y), 0.4 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
    (isOpen_lt continuous_const hcont).mem_nhds hr
  exact hopen.mono fun p hp ↦ vortexVel_outer hp

/-- On the inner open disc `r < 0.2` (in particular on `0 < r < 0.2`), both `vortexVelX` and
`vortexVelY` are $C^n$ smooth. -/
theorem contDiffAt_vortexVel_inner {x y : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2) < 0.2)
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (Function.uncurry vortexVelX) (x, y) ∧
      ContDiffAt ℝ n (Function.uncurry vortexVelY) (x, y) := by
  have hnh := nhds_vortex_inner hr
  refine ⟨?_, ?_⟩
  · have hlin : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ -5 * p.2) (x, y) :=
      (contDiff_const.mul contDiff_snd).contDiffAt
    exact hlin.congr_of_eventuallyEq (hnh.mono fun p hp ↦ hp.1)
  · have hlin : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ 5 * p.1) (x, y) :=
      (contDiff_const.mul contDiff_fst).contDiffAt
    exact hlin.congr_of_eventuallyEq (hnh.mono fun p hp ↦ hp.2)

/-- On the middle open annulus `0.2 < r < 0.4`, both `vortexVelX` and `vortexVelY` are
$C^n$ smooth. -/
theorem contDiffAt_vortexVel_middle {x y : ℝ}
    (hr1 : 0.2 < Real.sqrt (x ^ 2 + y ^ 2)) (hr2 : Real.sqrt (x ^ 2 + y ^ 2) < 0.4)
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (Function.uncurry vortexVelX) (x, y) ∧
      ContDiffAt ℝ n (Function.uncurry vortexVelY) (x, y) := by
  have hne : (x, y) ≠ (0, 0) := by
    intro h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    norm_num at hr1
  have hr_cd : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (x, y) := by
    simpa using contDiffAt_radius (x₀ := 0) (y₀ := 0) hne (n := n)
  have hr_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (lt_trans (by norm_num) hr1).ne'
  have hfac : ContDiffAt ℝ n
      (fun p : ℝ × ℝ ↦ 2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 5) (x, y) :=
    (contDiffAt_const.div hr_cd hr_ne).sub contDiffAt_const
  have hnh := nhds_vortex_middle hr1 hr2
  refine ⟨?_, ?_⟩
  · have hsm : ContDiffAt ℝ n
        (fun p : ℝ × ℝ ↦ -(2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 5) * p.2) (x, y) :=
      hfac.neg.mul contDiffAt_snd
    exact hsm.congr_of_eventuallyEq (hnh.mono fun p hp ↦ hp.1)
  · have hsm : ContDiffAt ℝ n
        (fun p : ℝ × ℝ ↦ (2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - 5) * p.1) (x, y) :=
      hfac.mul contDiffAt_fst
    exact hsm.congr_of_eventuallyEq (hnh.mono fun p hp ↦ hp.2)

/-- On the outer open region `0.4 < r`, both `vortexVelX` and `vortexVelY` are $C^n$ smooth. -/
theorem contDiffAt_vortexVel_outer {x y : ℝ} (hr : 0.4 < Real.sqrt (x ^ 2 + y ^ 2))
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (Function.uncurry vortexVelX) (x, y) ∧
      ContDiffAt ℝ n (Function.uncurry vortexVelY) (x, y) := by
  have hnh := nhds_vortex_outer hr
  exact ⟨contDiffAt_const.congr_of_eventuallyEq (hnh.mono fun p hp ↦ hp.1),
    contDiffAt_const.congr_of_eventuallyEq (hnh.mono fun p hp ↦ hp.2)⟩

private lemma vortexVel_partials_inner {x y : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2) < 0.2) :
    dx2 vortexVelX x y = 0 ∧ dy2 vortexVelX x y = -5 ∧
      dx2 vortexVelY x y = 5 ∧ dy2 vortexVelY x y = 0 := by
  have hnh := nhds_vortex_inner hr
  have hx_slice : ∀ᶠ s in nhds x, vortexVelX s y = -5 * y ∧ vortexVelY s y = 5 * s :=
    (Continuous.continuousAt (continuous_id.prodMk continuous_const)).eventually hnh
  have hy_slice : ∀ᶠ s in nhds y, vortexVelX x s = -5 * s ∧ vortexVelY x s = 5 * x :=
    (Continuous.continuousAt (continuous_const.prodMk continuous_id)).eventually hnh
  have hux : dx2 vortexVelX x y = 0 := by
    rw [dx2_def, Filter.EventuallyEq.deriv_eq (hx_slice.mono fun s hs ↦ hs.1), deriv_const]
  have huy : dy2 vortexVelX x y = -5 := by
    rw [dy2_def, Filter.EventuallyEq.deriv_eq (hy_slice.mono fun s hs ↦ hs.1)]
    have hd : HasDerivAt (fun s : ℝ ↦ -5 * s) (-5) y := by
      simpa using (hasDerivAt_id y).const_mul (-5 : ℝ)
    exact hd.deriv
  have hvx : dx2 vortexVelY x y = 5 := by
    rw [dx2_def, Filter.EventuallyEq.deriv_eq (hx_slice.mono fun s hs ↦ hs.2)]
    have hd : HasDerivAt (fun s : ℝ ↦ 5 * s) 5 x := by
      simpa using (hasDerivAt_id x).const_mul (5 : ℝ)
    exact hd.deriv
  have hvy : dy2 vortexVelY x y = 0 := by
    rw [dy2_def, Filter.EventuallyEq.deriv_eq (hy_slice.mono fun s hs ↦ hs.2), deriv_const]
  exact ⟨hux, huy, hvx, hvy⟩

private lemma vortexVel_partials_middle {x y : ℝ}
    (hr1 : 0.2 < Real.sqrt (x ^ 2 + y ^ 2)) (hr2 : Real.sqrt (x ^ 2 + y ^ 2) < 0.4) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    dx2 vortexVelX x y = 2 * x * y / r ^ 3 ∧
      dy2 vortexVelX x y = -(2 * x ^ 2 / r ^ 3) + 5 ∧
      dx2 vortexVelY x y = 2 * y ^ 2 / r ^ 3 - 5 ∧
      dy2 vortexVelY x y = -(2 * x * y / r ^ 3) := by
  intro r
  have hrpos : 0 < r := lt_trans (by norm_num) hr1
  have hrne : r ≠ 0 := hrpos.ne'
  have hrsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hnh := nhds_vortex_middle hr1 hr2
  have hx_slice : ∀ᶠ s in nhds x,
      vortexVelX s y = -(2 / Real.sqrt (s ^ 2 + y ^ 2) - 5) * y ∧
        vortexVelY s y = (2 / Real.sqrt (s ^ 2 + y ^ 2) - 5) * s :=
    (Continuous.continuousAt (continuous_id.prodMk continuous_const)).eventually hnh
  have hy_slice : ∀ᶠ s in nhds y,
      vortexVelX x s = -(2 / Real.sqrt (x ^ 2 + s ^ 2) - 5) * s ∧
        vortexVelY x s = (2 / Real.sqrt (x ^ 2 + s ^ 2) - 5) * x :=
    (Continuous.continuousAt (continuous_const.prodMk continuous_id)).eventually hnh
  have hrx := hasDerivAt_radius_x hrpos
  have hry := hasDerivAt_radius_y hrpos
  have hfx : HasDerivAt (fun s ↦ 2 / Real.sqrt (s ^ 2 + y ^ 2) - 5)
      (-2 * x / r ^ 3) x := by
    have hd := ((hasDerivAt_const x (2 : ℝ)).fun_div hrx hrne).sub_const 5
    refine hd.congr_deriv ?_
    dsimp only [r]
    field_simp [hrne]
    ring
  have hfy : HasDerivAt (fun s ↦ 2 / Real.sqrt (x ^ 2 + s ^ 2) - 5)
      (-2 * y / r ^ 3) y := by
    have hd := ((hasDerivAt_const y (2 : ℝ)).fun_div hry hrne).sub_const 5
    refine hd.congr_deriv ?_
    dsimp only [r]
    field_simp [hrne]
    ring
  have hux : dx2 vortexVelX x y = 2 * x * y / r ^ 3 := by
    rw [dx2_def, Filter.EventuallyEq.deriv_eq (hx_slice.mono fun s hs ↦ hs.1)]
    have hd := (hfx.fun_neg).mul_const y
    rw [hd.deriv]
    ring
  have huy : dy2 vortexVelX x y = -(2 * x ^ 2 / r ^ 3) + 5 := by
    rw [dy2_def, Filter.EventuallyEq.deriv_eq (hy_slice.mono fun s hs ↦ hs.1)]
    have hiy : HasDerivAt (fun s : ℝ ↦ s) 1 y := hasDerivAt_id y
    have hd := (hfy.fun_neg).fun_mul hiy
    rw [hd.deriv]
    change -(-2 * y / r ^ 3) * y + -(2 / r - 5) * 1 = -(2 * x ^ 2 / r ^ 3) + 5
    field_simp [hrne]
    nlinarith [hrsq]
  have hvx : dx2 vortexVelY x y = 2 * y ^ 2 / r ^ 3 - 5 := by
    rw [dx2_def, Filter.EventuallyEq.deriv_eq (hx_slice.mono fun s hs ↦ hs.2)]
    have hix : HasDerivAt (fun s : ℝ ↦ s) 1 x := hasDerivAt_id x
    have hd := hfx.fun_mul hix
    rw [hd.deriv]
    change (-2 * x / r ^ 3) * x + (2 / r - 5) * 1 = 2 * y ^ 2 / r ^ 3 - 5
    field_simp [hrne]
    nlinarith [hrsq]
  have hvy : dy2 vortexVelY x y = -(2 * x * y / r ^ 3) := by
    rw [dy2_def, Filter.EventuallyEq.deriv_eq (hy_slice.mono fun s hs ↦ hs.2)]
    have hd := hfy.mul_const x
    rw [hd.deriv]
    ring
  exact ⟨hux, huy, hvx, hvy⟩

private lemma vortexVel_partials_outer {x y : ℝ} (hr : 0.4 < Real.sqrt (x ^ 2 + y ^ 2)) :
    dx2 vortexVelX x y = 0 ∧ dy2 vortexVelX x y = 0 ∧
      dx2 vortexVelY x y = 0 ∧ dy2 vortexVelY x y = 0 := by
  have hnh := nhds_vortex_outer hr
  have hx_slice : ∀ᶠ s in nhds x, (s, y) ∈ {p : ℝ × ℝ |
      vortexVelX p.1 p.2 = 0 ∧ vortexVelY p.1 p.2 = 0} :=
    (Continuous.continuousAt (continuous_id.prodMk continuous_const)).eventually hnh
  have hy_slice : ∀ᶠ s in nhds y, (x, s) ∈ {p : ℝ × ℝ |
      vortexVelX p.1 p.2 = 0 ∧ vortexVelY p.1 p.2 = 0} :=
    (Continuous.continuousAt (continuous_const.prodMk continuous_id)).eventually hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dx2_def, Filter.EventuallyEq.deriv_eq (hx_slice.mono fun s hs ↦ hs.1), deriv_const]
  · rw [dy2_def, Filter.EventuallyEq.deriv_eq (hy_slice.mono fun s hs ↦ hs.1), deriv_const]
  · rw [dx2_def, Filter.EventuallyEq.deriv_eq (hx_slice.mono fun s hs ↦ hs.2), deriv_const]
  · rw [dy2_def, Filter.EventuallyEq.deriv_eq (hy_slice.mono fun s hs ↦ hs.2), deriv_const]

/-- Divergence vanishes on the inner smooth disc `r < 0.2` (in particular on `0 < r < 0.2`). -/
theorem div2D_vortexVel_inner {x y : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2) < 0.2) :
    div2D vortexVelX vortexVelY x y = 0 := by
  obtain ⟨hux, _, _, hvy⟩ := vortexVel_partials_inner hr
  rw [div2D_def, hux, hvy, add_zero]

/-- Divergence vanishes on the middle smooth annulus `0.2 < r < 0.4`. -/
theorem div2D_vortexVel_middle {x y : ℝ}
    (hr1 : 0.2 < Real.sqrt (x ^ 2 + y ^ 2)) (hr2 : Real.sqrt (x ^ 2 + y ^ 2) < 0.4) :
    div2D vortexVelX vortexVelY x y = 0 := by
  obtain ⟨hux, _, _, hvy⟩ := vortexVel_partials_middle hr1 hr2
  rw [div2D_def, hux, hvy]
  ring

/-- Divergence vanishes on the outer smooth region `0.4 < r`. -/
theorem div2D_vortexVel_outer {x y : ℝ} (hr : 0.4 < Real.sqrt (x ^ 2 + y ^ 2)) :
    div2D vortexVelX vortexVelY x y = 0 := by
  obtain ⟨hux, _, _, hvy⟩ := vortexVel_partials_outer hr
  rw [div2D_def, hux, hvy, add_zero]

/-- Combined divergence-free statement for `(vortexVelX, vortexVelY)` on every smooth open
region (`r < 0.2`, `0.2 < r < 0.4`, or `0.4 < r`). -/
theorem div2D_vortexVel_eq_zero_of_annulus {x y : ℝ}
    (hann : Real.sqrt (x ^ 2 + y ^ 2) < 0.2 ∨
      (0.2 < Real.sqrt (x ^ 2 + y ^ 2) ∧ Real.sqrt (x ^ 2 + y ^ 2) < 0.4) ∨
      0.4 < Real.sqrt (x ^ 2 + y ^ 2)) :
    div2D vortexVelX vortexVelY x y = 0 := by
  rcases hann with h1 | ⟨h1, h2⟩ | h2
  · exact div2D_vortexVel_inner h1
  · exact div2D_vortexVel_middle h1 h2
  · exact div2D_vortexVel_outer h2

/-- Local stationary acoustic equilibrium on each smooth annulus (`r < 0.2`, `0.2 < r < 0.4`,
or `0.4 < r`, covering `0 < r < 0.2`, `0.2 < r < 0.4`, and `0.4 < r`): the time-independent state
`(0, vortexVelX, vortexVelY)` is $C^n$ smooth near `(x, y, t)` and satisfies all three 2D linear
acoustic equations pointwise for every sound speed `c`. -/
theorem vortex_local_stationary_acoustic_equilibrium (c : ℝ) {x y t : ℝ}
    (hann : Real.sqrt (x ^ 2 + y ^ 2) < 0.2 ∨
      (0.2 < Real.sqrt (x ^ 2 + y ^ 2) ∧ Real.sqrt (x ^ 2 + y ^ 2) < 0.4) ∨
      0.4 < Real.sqrt (x ^ 2 + y ^ 2)) (n : WithTop ℕ∞) :
    let p : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let u : ℝ → ℝ → ℝ → ℝ := fun x' y' _ ↦ vortexVelX x' y'
    let v : ℝ → ℝ → ℝ → ℝ := fun x' y' _ ↦ vortexVelY x' y'
    (ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (x, y, t) ∧
      ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) (x, y, t)) ∧
      (dt' p x y t + c * (dx' u x y t + dy' v x y t) = 0 ∧
        dt' u x y t + c * dx' p x y t = 0 ∧
        dt' v x y t + c * dy' p x y t = 0) := by
  intro p u v
  have hproj : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hcd : ContDiffAt ℝ n (Function.uncurry vortexVelX) (x, y) ∧
      ContDiffAt ℝ n (Function.uncurry vortexVelY) (x, y) := by
    rcases hann with h1 | ⟨h1, h2⟩ | h2
    · exact contDiffAt_vortexVel_inner h1 n
    · exact contDiffAt_vortexVel_middle h1 h2 n
    · exact contDiffAt_vortexVel_outer h2 n
  have hdiv : div2D vortexVelX vortexVelY x y = 0 := div2D_vortexVel_eq_zero_of_annulus hann
  have hdiv_eq : dx' u x y t + dy' v x y t = 0 := by
    simpa [dx'_def, dy'_def, div2D_def, dx2_def, dy2_def, u, v] using hdiv
  have hu_eq : (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) =
      Function.uncurry vortexVelX ∘ fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1) := by rfl
  have hv_eq : (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) =
      Function.uncurry vortexVelY ∘ fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1) := by rfl
  have hu_cd : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (x, y, t) := by
    rw [hu_eq]
    exact hcd.1.comp (x, y, t) hproj.contDiffAt
  have hv_cd : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) (x, y, t) := by
    rw [hv_eq]
    exact hcd.2.comp (x, y, t) hproj.contDiffAt
  refine ⟨⟨hu_cd, hv_cd⟩, ?_, ?_, ?_⟩
  · rw [dt'_def, hdiv_eq]
    simp [p]
  · simp [dt'_def, dx'_def, p, u]
  · simp [dt'_def, dy'_def, p, v]

/-- Nonzero constant vorticity `10` on the inner smooth disc `r < 0.2` (in particular on
`0 < r < 0.2`). -/
theorem vorticity2D_vortexVel_inner {x y : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2) < 0.2) :
    vorticity2D vortexVelX vortexVelY x y = 10 ∧
      vorticity2D vortexVelX vortexVelY x y ≠ 0 := by
  obtain ⟨_, huy, hvx, _⟩ := vortexVel_partials_inner hr
  have hv : vorticity2D vortexVelX vortexVelY x y = 10 := by
    rw [vorticity2D_def, hvx, huy]
    norm_num
  exact ⟨hv, by rw [hv]; norm_num⟩

/-- Nonzero radially varying vorticity `2 / r - 10` on the middle smooth annulus
`0.2 < r < 0.4`. -/
theorem vorticity2D_vortexVel_middle {x y : ℝ}
    (hr1 : 0.2 < Real.sqrt (x ^ 2 + y ^ 2)) (hr2 : Real.sqrt (x ^ 2 + y ^ 2) < 0.4) :
    vorticity2D vortexVelX vortexVelY x y = 2 / Real.sqrt (x ^ 2 + y ^ 2) - 10 ∧
      vorticity2D vortexVelX vortexVelY x y < 0 ∧
      vorticity2D vortexVelX vortexVelY x y ≠ 0 := by
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hrpos : 0 < r := lt_trans (by norm_num) hr1
  have hrne : r ≠ 0 := hrpos.ne'
  have hrsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  obtain ⟨_, huy, hvx, _⟩ := vortexVel_partials_middle hr1 hr2
  have hv : vorticity2D vortexVelX vortexVelY x y = 2 / r - 10 := by
    rw [vorticity2D_def, hvx, huy]
    field_simp [hrne]
    nlinarith [hrsq]
  have hneg : vorticity2D vortexVelX vortexVelY x y < 0 := by
    rw [hv]
    have hlt : 2 / r < 10 := by
      rw [div_lt_iff₀ hrpos]
      linarith
    linarith
  exact ⟨hv, hneg, hneg.ne⟩

/-- Vanishing vorticity on the outer smooth region `0.4 < r`. -/
theorem vorticity2D_vortexVel_outer {x y : ℝ} (hr : 0.4 < Real.sqrt (x ^ 2 + y ^ 2)) :
    vorticity2D vortexVelX vortexVelY x y = 0 := by
  obtain ⟨_, huy, hvx, _⟩ := vortexVel_partials_outer hr
  rw [vorticity2D_def, hvx, huy, sub_self]

end HighFreqAndVortex

end Papers.arxiv_2205_07572
