module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2207_02954.ElementCorrection
public import Papers.arxiv_2207_02954.EulerFluxes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical 1D PDE, Characteristic, Buckley–Leverett, and Euler Benchmarks

Exact analytical PDE solutions, nodal Lagrange interpolation nonlinearity, general and sinusoidal
1D inviscid Burgers characteristic solvers with shock breakdown at `t_c = 5`, Buckley–Leverett
flux monotonicity and unique convexity/concavity inflection analysis, and 1D Euler density-wave PDE
satisfaction and Riemann initial state positivity.

## Main declarations

* **1D linear & variable advection**: `Papers.«arxiv-2207.02954».advectConstSol`,
  `claExact`, `relL2NormChange`, `wavePacketInit`, `wavePacketSol`,
  `contDiff_wavePacketInit`, `wavePacketSol_satisfies_pde`, `abs_wavePacketSol_le_one`,
  `squareHatInit`, `integral_squareHatInit`, `jiangShuGaussian`, `jiangShuParabolic`,
  `jiangShuBeta`, `compositeSignalInit`, `compositeSignalInit_mem_Icc`,
  `lagrange_nodalReconstruct_mul_ne_gl_one`, `vlaLinearSol`, `vlaLinearInit`, `vlaQuadSol`,
  `vlaQuadInit`.
* **1D inviscid Burgers**: `Papers.«arxiv-2207.02954».burgersFlux`, `burgersCharMap`,
  `burgersCharMapInv`, `burgersSinInit`, `burgersChar`, `burgersCharInv`, `burgersSinSol`,
  `burgersSinSol_satisfies_pde`, `deriv_burgersChar_critical`, `deriv_burgersChar_neg_of_five_lt`.
* **Buckley–Leverett flux & initial datum**: `Papers.«arxiv-2207.02954».buckleyLeverettFlux`,
  `strictMonoOn_buckleyLeverettFlux`, `existsUnique_buckleyLeverett_inflection`,
  `buckleyLeverettInflection`, `strictConvexOn_buckleyLeverettFlux`,
  `strictConcaveOn_buckleyLeverettFlux`, `buckleyLeverettInit`, `buckleyLeverettInit_mem_Icc`.
* **1D Euler benchmarks**: `Papers.«arxiv-2207.02954».euler1DSmoothDensity`,
  `euler1DSmoothState`, `euler1DSmoothState_satisfies_pde`, `sodInit`, `laxInit`, `shuOsherInit`,
  `blastWaveInit`, `stationaryContactInit`, `toroTest5Init`, `riemann_benchmarks_pos`.

## Source correspondence

* `paper.tex`: Sections 8.1 (`\label{sec:cla}`,
  `\label{sec:non-smooth1d}`), 8.2 (`\label{sec: vla}`), 8.3 (1D Burgers), 8.4
  (Buckley–Leverett), and 9 (`\label{sec:res1dsys}`, `\label{eq:sod}`, `\label{eq:shuosher}`).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2207_02954

/-! ### 1. 1D Constant- and Variable-Speed Linear Advection (Sections 8.1–8.2) -/

section Advection1D

/-- Exact traveling-wave solution $u(x, t) = u_0(x - a t)$ for $u_t + a u_x = 0$. -/
def advectConstSol (a : ℝ) (u0 : ℝ → ℝ) (x t : ℝ) : ℝ := u0 (x - a * t)

theorem advectConstSol_def (a : ℝ) (u0 : ℝ → ℝ) :
    advectConstSol a u0 = fun x t ↦ u0 (x - a * t) := rfl

@[grind =] theorem advectConstSol_apply (a : ℝ) (u0 : ℝ → ℝ) (x t : ℝ) :
    advectConstSol a u0 x t = u0 (x - a * t) := rfl

@[simp] theorem advectConstSol_zero (a : ℝ) (u0 : ℝ → ℝ) (x : ℝ) :
    advectConstSol a u0 x 0 = u0 x := by simp [advectConstSol_apply]

/-- For any $C^1$ datum `u0`, `advectConstSol a u0` satisfies $u_t + a u_x = 0$. -/
theorem advectConstSol_satisfies_pde (a : ℝ) {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) (x t : ℝ) :
    deriv (advectConstSol a u0 x) t + a * deriv (fun s ↦ advectConstSol a u0 s t) x = 0 := by
  have hd := (hu0.differentiable one_ne_zero (x - a * t)).hasDerivAt
  have hlt : HasDerivAt (fun τ : ℝ ↦ x - a * τ) (-a) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).const_sub x
  have hlx : HasDerivAt (fun s : ℝ ↦ s - a * t) 1 x := by
    simpa using (hasDerivAt_id' x).sub_const (a * t)
  have ht : HasDerivAt (advectConstSol a u0 x) (deriv u0 (x - a * t) * (-a)) t := hd.comp t hlt
  have hx : HasDerivAt (fun s ↦ advectConstSol a u0 s t) (deriv u0 (x - a * t) * 1) x :=
    hd.comp x hlx
  rw [ht.deriv, hx.deriv]; ring

/-- Constant-speed (`a = 1`) smooth sine benchmark $u(x, t) = \sin(2\pi(x - t))$. -/
noncomputable def claExact (x t : ℝ) : ℝ := Real.sin (2 * Real.pi * (x - t))

theorem claExact_def : claExact = fun x t ↦ Real.sin (2 * Real.pi * (x - t)) := rfl

@[grind =] theorem claExact_apply (x t : ℝ) :
    claExact x t = Real.sin (2 * Real.pi * (x - t)) := rfl

@[simp] theorem claExact_zero (x : ℝ) : claExact x 0 = Real.sin (2 * Real.pi * x) := by
  simp [claExact_apply]

theorem claExact_periodic (x t : ℝ) : claExact (x + 1) t = claExact x t := by
  rw [claExact_apply, claExact_apply,
    show 2 * Real.pi * (x + 1 - t) = 2 * Real.pi * (x - t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

theorem claExact_satisfies_pde (x t : ℝ) :
    deriv (claExact x) t + deriv (fun s ↦ claExact s t) x = 0 := by
  have hsin : ContDiff ℝ 1 (fun z : ℝ ↦ Real.sin (2 * Real.pi * z)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hpde := advectConstSol_satisfies_pde 1 hsin x t
  have h1 : advectConstSol 1 (fun z ↦ Real.sin (2 * Real.pi * z)) x = claExact x := by
    ext τ; simp [advectConstSol_apply, claExact_apply]
  have h2 : (fun s ↦ advectConstSol 1 (fun z ↦ Real.sin (2 * Real.pi * z)) s t) =
      fun s ↦ claExact s t := by ext s; simp [advectConstSol_apply, claExact_apply]
  rw [h1, h2, one_mul] at hpde; exact hpde

/-- Relative change $\|u_h(t)\|_2^* = (\|u_h(t)\|_2 - \|u_h(0)\|_2) / \|u_h(0)\|_2$ in the
$L^2$ norm with respect to the initial value. -/
noncomputable def relL2NormChange (normT norm0 : ℝ) : ℝ := (normT - norm0) / norm0

theorem relL2NormChange_def :
    relL2NormChange = fun normT norm0 ↦ (normT - norm0) / norm0 := rfl

@[grind =] theorem relL2NormChange_apply (normT norm0 : ℝ) :
    relL2NormChange normT norm0 = (normT - norm0) / norm0 := rfl

theorem relL2NormChange_self {norm0 : ℝ} (h0 : norm0 ≠ 0) :
    relL2NormChange norm0 norm0 = 0 := by
  rw [relL2NormChange_apply, div_eq_iff h0]; ring

theorem relL2NormChange_nonneg_iff {normT norm0 : ℝ} (h0 : 0 < norm0) :
    0 ≤ relL2NormChange normT norm0 ↔ norm0 ≤ normT := by
  rw [relL2NormChange_apply, le_div_iff₀ h0, zero_mul, sub_nonneg]

/-- Broadband wave-packet initial datum $u_0(x) = e^{-10 x^2} \sin(10 \pi x)$. -/
noncomputable def wavePacketInit (x : ℝ) : ℝ :=
  Real.exp (-10 * x ^ 2) * Real.sin (10 * Real.pi * x)

theorem wavePacketInit_def :
    wavePacketInit = fun x ↦ Real.exp (-10 * x ^ 2) * Real.sin (10 * Real.pi * x) := rfl

@[grind =] theorem wavePacketInit_apply (x : ℝ) :
    wavePacketInit x = Real.exp (-10 * x ^ 2) * Real.sin (10 * Real.pi * x) := rfl

/-- Exact constant-speed (`a = 1`) traveling wave-packet solution. -/
noncomputable def wavePacketSol (x t : ℝ) : ℝ := advectConstSol 1 wavePacketInit x t

theorem wavePacketSol_def : wavePacketSol = advectConstSol 1 wavePacketInit := rfl

@[grind =] theorem wavePacketSol_apply (x t : ℝ) :
    wavePacketSol x t = advectConstSol 1 wavePacketInit x t := rfl

@[simp] theorem wavePacketSol_zero (x : ℝ) : wavePacketSol x 0 = wavePacketInit x := by
  simp [wavePacketSol_apply]

/-- `wavePacketInit` is $C^1$ smooth on $\mathbb{R}$. -/
theorem contDiff_wavePacketInit : ContDiff ℝ 1 wavePacketInit := by
  rw [wavePacketInit_def]
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- `wavePacketSol` satisfies $\partial_t u + \partial_x u = 0$ everywhere on $\mathbb{R}^2$. -/
theorem wavePacketSol_satisfies_pde (x t : ℝ) :
    deriv (wavePacketSol x) t + deriv (fun s ↦ wavePacketSol s t) x = 0 := by
  have hpde := advectConstSol_satisfies_pde 1 contDiff_wavePacketInit x t
  rwa [one_mul] at hpde

/-- Amplitude bound `|wavePacketSol x t| ≤ 1` everywhere on `ℝ^2`. -/
theorem abs_wavePacketSol_le_one (x t : ℝ) : |wavePacketSol x t| ≤ 1 := by
  rw [wavePacketSol_apply, advectConstSol_apply, wavePacketInit_apply, abs_mul]
  have hexp : |Real.exp (-10 * (x - 1 * t) ^ 2)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [sq_nonneg (x - 1 * t)]
  calc |Real.exp (-10 * (x - 1 * t) ^ 2)| * |Real.sin (10 * Real.pi * (x - 1 * t))|
      ≤ 1 * 1 := mul_le_mul hexp (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Discontinuous square-hat initial datum on `[0, 1]` (`1` on `(0.25, 0.75)`). -/
noncomputable def squareHatInit (x : ℝ) : ℝ :=
  if (1 / 4 : ℝ) < x ∧ x < 3 / 4 then 1 else 0

theorem squareHatInit_def :
    squareHatInit = fun x ↦ if (1 / 4 : ℝ) < x ∧ x < 3 / 4 then 1 else 0 := rfl

@[grind =] theorem squareHatInit_apply (x : ℝ) :
    squareHatInit x = if (1 / 4 : ℝ) < x ∧ x < 3 / 4 then 1 else 0 := rfl

theorem squareHatInit_mem_Icc (x : ℝ) : squareHatInit x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [squareHatInit_apply]; split_ifs <;> norm_num

/-- Total mass $\int_0^1 u(x, 0)\,dx = 1 / 2$ of the square-hat initial profile. -/
theorem integral_squareHatInit : ∫ x in (0 : ℝ)..1, squareHatInit x = 1 / 2 := by
  have hind : squareHatInit = (Set.Ioo (1 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [squareHatInit_apply, Set.indicator_apply]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo (1 / 4 : ℝ) (3 / 4) = Set.Ioo (1 / 4 : ℝ) (3 / 4) :=
    Set.inter_eq_self_of_subset_right fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hind, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.setIntegral_indicator measurableSet_Ioo, hinter,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Jiang–Shu Gaussian pulse $G(x, \beta, z) = e^{-\beta (x - z)^2}$. -/
noncomputable def jiangShuGaussian (x β z : ℝ) : ℝ := Real.exp (-β * (x - z) ^ 2)

theorem jiangShuGaussian_def :
    jiangShuGaussian = fun x β z ↦ Real.exp (-β * (x - z) ^ 2) := rfl

@[grind =] theorem jiangShuGaussian_apply (x β z : ℝ) :
    jiangShuGaussian x β z = Real.exp (-β * (x - z) ^ 2) := rfl

/-- Jiang–Shu semi-ellipse $F(x, \alpha, a) = \sqrt{1 - \alpha^2 (x - a)^2}$. -/
noncomputable def jiangShuParabolic (x α a : ℝ) : ℝ :=
  Real.sqrt (1 - α ^ 2 * (x - a) ^ 2)

theorem jiangShuParabolic_def :
    jiangShuParabolic = fun x α a ↦ Real.sqrt (1 - α ^ 2 * (x - a) ^ 2) := rfl

@[grind =] theorem jiangShuParabolic_apply (x α a : ℝ) :
    jiangShuParabolic x α a = Real.sqrt (1 - α ^ 2 * (x - a) ^ 2) := rfl

/-- Jiang–Shu Gaussian decay constant $\beta = \log 2 / (36 \delta^2)$ with $\delta = 0.005$. -/
noncomputable def jiangShuBeta : ℝ := Real.log 2 / (36 * (0.005 : ℝ) ^ 2)

theorem jiangShuBeta_def : jiangShuBeta = Real.log 2 / (36 * (0.005 : ℝ) ^ 2) := rfl

theorem jiangShuBeta_pos : 0 < jiangShuBeta :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- Jiang–Shu composite signal combining Gaussian, square, triangular, and parabolic waves. -/
noncomputable def compositeSignalInit (x : ℝ) : ℝ :=
  if (-0.8 : ℝ) ≤ x ∧ x ≤ -0.6 then jiangShuGaussian x jiangShuBeta (-0.7)
  else if (-0.4 : ℝ) ≤ x ∧ x ≤ -0.2 then 1
  else if (0 : ℝ) ≤ x ∧ x ≤ 0.2 then 1 - |10 * (x - 0.1)|
  else if (0.4 : ℝ) ≤ x ∧ x ≤ 0.6 then jiangShuParabolic x 10 0.5
  else 0

theorem compositeSignalInit_def : compositeSignalInit = fun x ↦
    if (-0.8 : ℝ) ≤ x ∧ x ≤ -0.6 then jiangShuGaussian x jiangShuBeta (-0.7)
    else if (-0.4 : ℝ) ≤ x ∧ x ≤ -0.2 then 1
    else if (0 : ℝ) ≤ x ∧ x ≤ 0.2 then 1 - |10 * (x - 0.1)|
    else if (0.4 : ℝ) ≤ x ∧ x ≤ 0.6 then jiangShuParabolic x 10 0.5
    else 0 := rfl

@[grind =] theorem compositeSignalInit_apply (x : ℝ) :
    compositeSignalInit x =
      if (-0.8 : ℝ) ≤ x ∧ x ≤ -0.6 then jiangShuGaussian x jiangShuBeta (-0.7)
      else if (-0.4 : ℝ) ≤ x ∧ x ≤ -0.2 then 1
      else if (0 : ℝ) ≤ x ∧ x ≤ 0.2 then 1 - |10 * (x - 0.1)|
      else if (0.4 : ℝ) ≤ x ∧ x ≤ 0.6 then jiangShuParabolic x 10 0.5
      else 0 := rfl

/-- Range containment `compositeSignalInit x ∈ [0, 1]` for all `x : ℝ`. -/
theorem compositeSignalInit_mem_Icc (x : ℝ) : compositeSignalInit x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [compositeSignalInit_apply]; split_ifs with _ _ h3 _
  · rw [jiangShuGaussian_apply]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr jiangShuBeta_pos.le) (sq_nonneg _))⟩
  · norm_num
  · have habs : |10 * (x - 0.1)| ≤ 1 := abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (10 * (x - 0.1))]⟩
  · rw [jiangShuParabolic_apply]
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩⟩
    nlinarith [sq_nonneg (x - 0.5)]
  · norm_num

theorem jiangShuParabolic_sq {x : ℝ} (hx : x ∈ Set.Icc (0.4 : ℝ) 0.6) :
    jiangShuParabolic x 10 0.5 ^ 2 = 1 - 10 ^ 2 * (x - 0.5) ^ 2 := by
  rw [jiangShuParabolic_apply]
  exact Real.sq_sqrt (by nlinarith [sq_nonneg (x - 0.5), hx.1, hx.2])

theorem compositeSignalInit_eq_gaussian {x : ℝ} (hx : x ∈ Set.Icc (-0.8 : ℝ) (-0.6)) :
    compositeSignalInit x = jiangShuGaussian x jiangShuBeta (-0.7) := by
  rw [compositeSignalInit_apply]; split_ifs with h1
  · rfl
  all_goals exact absurd ⟨hx.1, hx.2⟩ h1

theorem compositeSignalInit_eq_one {x : ℝ} (hx : x ∈ Set.Icc (-0.4 : ℝ) (-0.2)) :
    compositeSignalInit x = 1 := by
  rw [compositeSignalInit_apply]; split_ifs with h1 h2
  · linarith [h1.2, hx.1]
  · rfl
  all_goals exact absurd ⟨hx.1, hx.2⟩ h2

theorem compositeSignalInit_eq_triangle {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 0.2) :
    compositeSignalInit x = 1 - |10 * (x - 0.1)| := by
  rw [compositeSignalInit_apply]; split_ifs with h1 h2 h3
  · linarith [h1.2, hx.1]
  · linarith [h2.2, hx.1]
  · rfl
  all_goals exact absurd ⟨hx.1, hx.2⟩ h3

theorem compositeSignalInit_eq_parabolic {x : ℝ} (hx : x ∈ Set.Icc (0.4 : ℝ) 0.6) :
    compositeSignalInit x = jiangShuParabolic x 10 0.5 := by
  rw [compositeSignalInit_apply]; split_ifs with h1 h2 h3 h4
  · linarith [h1.2, hx.1]
  · linarith [h2.2, hx.1]
  · linarith [h3.2, hx.1]
  · rfl
  · exact absurd ⟨hx.1, hx.2⟩ h4

/-- **Nonlinearity of nodal Lagrange interpolation on variable-flux data** (Section 8.2):
on 2-point GL nodes (`N = 1`) with `a(x) = x ^ 2` and `u(x) = x`,
`Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j) * u (ξ j)) t = (5 / 6) * t - 1 / 6`, whereas
`Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j)) t * Lagrange.nodalReconstruct ξ ... = (t - 1/6) * t`;
they differ concretely at `t = 0` and `t = 1`. -/
theorem lagrange_nodalReconstruct_mul_ne_gl_one :
    let ξ := Quadrature.gaussLegendreUnitNodes 1
    let a : ℝ → ℝ := fun x ↦ x ^ 2
    let u : ℝ → ℝ := fun x ↦ x
    (∀ t : ℝ,
      Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j) * u (ξ j)) t = (5 / 6 : ℝ) * t - 1 / 6 ∧
      Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j)) t = t - 1 / 6 ∧
      Lagrange.nodalReconstruct ξ (fun j ↦ u (ξ j)) t = t) ∧
    Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j) * u (ξ j)) 0 ≠
      Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j)) 0 *
        Lagrange.nodalReconstruct ξ (fun j ↦ u (ξ j)) 0 ∧
    Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j) * u (ξ j)) 1 ≠
      Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j)) 1 *
        Lagrange.nodalReconstruct ξ (fun j ↦ u (ξ j)) 1 := by
  intro ξ a u; have hinj := Quadrature.injective_gaussLegendreUnitNodes 1
  have hsq : ∀ j : Fin 2, (ξ j) ^ 2 = ξ j - 1 / 6 := fun j ↦ by
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j
    · dsimp [ξ]; rw [Quadrature.gaussLegendreUnitNodes_one_zero]; field_simp [hpos.ne']; nlinarith
    · dsimp [ξ]; rw [Quadrature.gaussLegendreUnitNodes_one_one]; field_simp [hpos.ne']; nlinarith
  have hcu : ∀ j : Fin 2, (ξ j) ^ 2 * ξ j = (5 / 6 : ℝ) * ξ j - 1 / 6 := fun j ↦ by
    calc (ξ j) ^ 2 * ξ j = (ξ j - 1 / 6) * ξ j := by rw [hsq j]
      _ = (5 / 6 : ℝ) * ξ j - 1 / 6 := by
        rw [show (ξ j - 1 / 6) * ξ j = (ξ j) ^ 2 - (1 / 6 : ℝ) * ξ j by ring, hsq j]; ring
  have hform : ∀ t : ℝ,
      Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j) * u (ξ j)) t = (5 / 6 : ℝ) * t - 1 / 6 ∧
      Lagrange.nodalReconstruct ξ (fun j ↦ a (ξ j)) t = t - 1 / 6 ∧
      Lagrange.nodalReconstruct ξ (fun j ↦ u (ξ j)) t = t := fun t ↦ by
    let p3 : ℝ[X] := Polynomial.C (5 / 6 : ℝ) * Polynomial.X - Polynomial.C (1 / 6 : ℝ)
    let p2 : ℝ[X] := Polynomial.X - Polynomial.C (1 / 6 : ℝ)
    have hp3 : p3.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
    have hp2 : p2.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    refine ⟨?_, ?_, ?_⟩
    · rw [show (fun j ↦ a (ξ j) * u (ξ j)) = fun j ↦ p3.eval (ξ j) from
        funext fun j ↦ by simp [a, u, p3, hcu j],
        Lagrange.nodalReconstruct_eval_poly hinj hp3]; simp [p3]
    · rw [show (fun j ↦ a (ξ j)) = fun j ↦ p2.eval (ξ j) from
        funext fun j ↦ by simp [a, p2, hsq j],
        Lagrange.nodalReconstruct_eval_poly hinj hp2]; simp [p2]
    · rw [show (fun j ↦ u (ξ j)) = fun j ↦ Polynomial.X.eval (ξ j) from
        funext fun j ↦ by simp [u],
        Lagrange.nodalReconstruct_eval_poly hinj Polynomial.natDegree_X_le]; simp
  refine ⟨hform, ?_, ?_⟩
  · rcases hform 0 with ⟨h0a, h0b, h0c⟩; rw [h0a, h0b, h0c]; norm_num
  · rcases hform 1 with ⟨h1a, h1b, h1c⟩; rw [h1a, h1b, h1c]; norm_num

/-- Exact solution $u(x, t) = e^{-t} u_0(x e^{-t})$ for variable-speed advection
$u_t + (x u)_x = 0$. -/
noncomputable def vlaLinearSol (u0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-t) * u0 (x * Real.exp (-t))

theorem vlaLinearSol_def (u0 : ℝ → ℝ) :
    vlaLinearSol u0 = fun x t ↦ Real.exp (-t) * u0 (x * Real.exp (-t)) := rfl

@[grind =] theorem vlaLinearSol_apply (u0 : ℝ → ℝ) (x t : ℝ) :
    vlaLinearSol u0 x t = Real.exp (-t) * u0 (x * Real.exp (-t)) := rfl

@[simp] theorem vlaLinearSol_zero (u0 : ℝ → ℝ) (x : ℝ) :
    vlaLinearSol u0 x 0 = u0 x := by simp [vlaLinearSol_apply]

/-- For any $C^1$ datum `u0`, `vlaLinearSol u0` satisfies $u_t + (x u)_x = 0$. -/
theorem vlaLinearSol_satisfies_pde {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) (x t : ℝ) :
    deriv (vlaLinearSol u0 x) t + deriv (fun s ↦ s * vlaLinearSol u0 s t) x = 0 := by
  set e := Real.exp (-t); set y := x * e
  have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-e) t := by
    simpa [e] using (hasDerivAt_id' t).neg.exp
  have hu := (hu0.differentiable one_ne_zero y).hasDerivAt
  have ht : HasDerivAt (vlaLinearSol u0 x) ((-e) * u0 y + e * (deriv u0 y * (x * (-e)))) t :=
    he.fun_mul (hu.comp t (he.const_mul x))
  have hx : HasDerivAt (fun s ↦ s * vlaLinearSol u0 s t)
      (1 * (e * u0 y) + x * (e * (deriv u0 y * (1 * e)))) x :=
    (hasDerivAt_id' x).fun_mul ((hu.comp x ((hasDerivAt_id' x).mul_const e)).const_mul e)
  rw [ht.deriv, hx.deriv]; ring

/-- Initial condition $u_0(x) = \sin(12(x - 0.1))$ for variable-speed advection $a(x) = x$. -/
noncomputable def vlaLinearInit (x : ℝ) : ℝ := Real.sin (12 * (x - 1 / 10))

theorem vlaLinearInit_def : vlaLinearInit = fun x ↦ Real.sin (12 * (x - 1 / 10)) := rfl

@[grind =] theorem vlaLinearInit_apply (x : ℝ) :
    vlaLinearInit x = Real.sin (12 * (x - 1 / 10)) := rfl

/-- Exact PDE satisfaction and boundary-speed positivity on `[0.1, 2π]` for `a(x) = x`. -/
theorem vlaLinear_benchmark (x t : ℝ) :
    deriv (vlaLinearSol vlaLinearInit x) t +
        deriv (fun s ↦ s * vlaLinearSol vlaLinearInit s t) x = 0 ∧
      (∀ y ∈ Set.Icc (1 / 10 : ℝ) (2 * Real.pi), 0 < y) ∧ (1 / 10 : ℝ) < 2 * Real.pi :=
  ⟨vlaLinearSol_satisfies_pde
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))) x t,
    fun _ hy ↦ lt_of_lt_of_le (by norm_num) hy.1, by linarith [Real.pi_gt_three]⟩

/-- Exact solution $u(x, t) = u_0(x / (1 + t x)) / (1 + t x)^2$ for $u_t + (x^2 u)_x = 0$. -/
noncomputable def vlaQuadSol (u0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  u0 (x / (1 + t * x)) / (1 + t * x) ^ 2

theorem vlaQuadSol_def (u0 : ℝ → ℝ) :
    vlaQuadSol u0 = fun x t ↦ u0 (x / (1 + t * x)) / (1 + t * x) ^ 2 := rfl

@[grind =] theorem vlaQuadSol_apply (u0 : ℝ → ℝ) (x t : ℝ) :
    vlaQuadSol u0 x t = u0 (x / (1 + t * x)) / (1 + t * x) ^ 2 := rfl

@[simp] theorem vlaQuadSol_zero (u0 : ℝ → ℝ) (x : ℝ) :
    vlaQuadSol u0 x 0 = u0 x := by simp [vlaQuadSol_apply]

/-- For any $C^1$ datum `u0`, `vlaQuadSol u0` satisfies $u_t + (x^2 u)_x = 0$ wherever
`1 + t * x ≠ 0`. -/
theorem vlaQuadSol_satisfies_pde {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {x t : ℝ}
    (hden : 1 + t * x ≠ 0) :
    deriv (vlaQuadSol u0 x) t + deriv (fun s ↦ s ^ 2 * vlaQuadSol u0 s t) x = 0 := by
  set D := 1 + t * x; set y := x / D; have hden2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hu := (hu0.differentiable one_ne_zero y).hasDerivAt
  have hD_t : HasDerivAt (fun τ : ℝ ↦ 1 + τ * x) x t := by
    simpa using ((hasDerivAt_id' t).mul_const x).const_add 1
  have ht : HasDerivAt (vlaQuadSol u0 x)
      ((deriv u0 y * (-(x * x) / D ^ 2) * D ^ 2 - u0 y * (2 * D * x)) / (D ^ 2) ^ 2) t :=
    (hu.comp t (by simpa [D] using (hasDerivAt_const t x).fun_div hD_t hden)).fun_div
      (by simpa [D] using hD_t.fun_pow 2) hden2
  have hD_x : HasDerivAt (fun s : ℝ ↦ 1 + t * s) t x := by
    simpa using ((hasDerivAt_id' x).const_mul t).const_add 1
  have hD2_x : HasDerivAt (fun s : ℝ ↦ (1 + t * s) ^ 2) (2 * D * t) x := by
    simpa [D] using hD_x.fun_pow 2
  have hnum_x : HasDerivAt (fun s ↦ s ^ 2 * u0 (s / (1 + t * s)))
      (2 * x * u0 y + x ^ 2 * (deriv u0 y * ((1 * D - x * t) / D ^ 2))) x := by
    simpa [y] using ((hasDerivAt_id' x).fun_pow 2).fun_mul
      (hu.comp x (by simpa [D] using (hasDerivAt_id' x).fun_div hD_x hden))
  have hx : HasDerivAt (fun s ↦ s ^ 2 * vlaQuadSol u0 s t)
      (((2 * x * u0 y + x ^ 2 * (deriv u0 y * ((1 * D - x * t) / D ^ 2))) * D ^ 2 -
        x ^ 2 * u0 y * (2 * D * t)) / (D ^ 2) ^ 2) x := by
    have hdiv := hnum_x.fun_div hD2_x hden2
    refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [vlaQuadSol_apply, mul_div_assoc']
  rw [ht.deriv, hx.deriv, show 1 * D - x * t = 1 from by dsimp [D]; ring]
  field_simp [hden]; ring

/-- Initial condition $u_0(x) = \cos(\pi x / 2)$ for variable-speed advection $a(x) = x^2$. -/
noncomputable def vlaQuadInit (x : ℝ) : ℝ := Real.cos (Real.pi * x / 2)

theorem vlaQuadInit_def : vlaQuadInit = fun x ↦ Real.cos (Real.pi * x / 2) := rfl

@[grind =] theorem vlaQuadInit_apply (x : ℝ) :
    vlaQuadInit x = Real.cos (Real.pi * x / 2) := rfl

/-- Exact PDE satisfaction and boundary-speed positivity on `x ∈ [0.1, 1], t ≥ 0`. -/
theorem vlaQuad_benchmark {x t : ℝ} (hx : x ∈ Set.Icc (1 / 10 : ℝ) 1) (ht : 0 ≤ t) :
    1 + t * x ≠ 0 ∧
      deriv (vlaQuadSol vlaQuadInit x) t +
        deriv (fun s ↦ s ^ 2 * vlaQuadSol vlaQuadInit s t) x = 0 ∧ 0 < x ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hden_pos : 0 < 1 + t * x := by nlinarith
  exact ⟨hden_pos.ne', vlaQuadSol_satisfies_pde
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)) hden_pos.ne',
    sq_pos_of_pos hx_pos⟩

end Advection1D

/-! ### 2. 1D Inviscid Burgers Equation and Shock Formation Time `t_c = 5` (Section 8.3) -/

section Burgers1D

/-- 1D inviscid Burgers flux $f(u) = u^2 / 2$. -/
noncomputable def burgersFlux (u : ℝ) : ℝ := u ^ 2 / 2

theorem burgersFlux_def : burgersFlux = fun u ↦ u ^ 2 / 2 := rfl

@[grind =] theorem burgersFlux_apply (u : ℝ) : burgersFlux u = u ^ 2 / 2 := rfl

theorem hasDerivAt_burgersFlux (u : ℝ) : HasDerivAt burgersFlux u u := by
  simpa [burgersFlux_def] using ((hasDerivAt_id' u).fun_pow 2).div_const 2

@[simp] theorem deriv_burgersFlux (u : ℝ) : deriv burgersFlux u = u :=
  (hasDerivAt_burgersFlux u).deriv

/-- General Burgers characteristic map $\Phi_\tau(\xi) = \xi + \tau u_0(\xi)$. -/
noncomputable def burgersCharMap (u0 : ℝ → ℝ) (τ ξ : ℝ) : ℝ := ξ + τ * u0 ξ

theorem burgersCharMap_def (u0 : ℝ → ℝ) (τ : ℝ) :
    burgersCharMap u0 τ = fun ξ ↦ ξ + τ * u0 ξ := rfl

@[grind =] theorem burgersCharMap_apply (u0 : ℝ → ℝ) (τ ξ : ℝ) :
    burgersCharMap u0 τ ξ = ξ + τ * u0 ξ := rfl

/-- Characteristic inverse map $\xi = \Phi_\tau^{-1}(z)$ for `burgersCharMap u0 τ`. -/
noncomputable def burgersCharMapInv (u0 : ℝ → ℝ) (τ z : ℝ) : ℝ :=
  Function.invFun (burgersCharMap u0 τ) z

theorem burgersCharMapInv_def (u0 : ℝ → ℝ) (τ : ℝ) :
    burgersCharMapInv u0 τ = Function.invFun (burgersCharMap u0 τ) := rfl

@[grind =] theorem burgersCharMapInv_apply (u0 : ℝ → ℝ) (τ z : ℝ) :
    burgersCharMapInv u0 τ z = Function.invFun (burgersCharMap u0 τ) z := rfl

theorem hasDerivAt_burgersCharMap {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) (τ ξ : ℝ) :
    HasDerivAt (burgersCharMap u0 τ) (1 + τ * deriv u0 ξ) ξ :=
  (hasDerivAt_id' ξ).fun_add (((hu0.differentiable one_ne_zero ξ).hasDerivAt).const_mul τ)

private lemma charMap_deriv_pos {u0 : ℝ → ℝ} {L : ℝ} (hL : ∀ ξ, |deriv u0 ξ| ≤ L)
    {τ : ℝ} (hτ : |τ| * L < 1) (ξ : ℝ) :
    1 - |τ| * L ≤ 1 + τ * deriv u0 ξ ∧ 0 < 1 - |τ| * L := by
  have hbd : |τ * deriv u0 ξ| ≤ |τ| * L := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hL ξ) (abs_nonneg τ)
  exact ⟨by linarith [(abs_le.mp hbd).1], sub_pos.mpr hτ⟩

theorem strictMono_burgersCharMap {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {L : ℝ}
    (hL : ∀ ξ, |deriv u0 ξ| ≤ L) {τ : ℝ} (hτ : |τ| * L < 1) : StrictMono (burgersCharMap u0 τ) :=
  strictMono_of_deriv_pos fun ξ ↦ by
    rw [(hasDerivAt_burgersCharMap hu0 τ ξ).deriv]; have h := charMap_deriv_pos hL hτ ξ; linarith

private lemma charMap_lower_bound {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {L : ℝ}
    (hL : ∀ ξ, |deriv u0 ξ| ≤ L) {τ : ℝ} (hτ : |τ| * L < 1) (ξ₁ ξ₂ : ℝ) :
    (1 - |τ| * L) * |ξ₁ - ξ₂| ≤ |burgersCharMap u0 τ ξ₁ - burgersCharMap u0 τ ξ₂| := by
  have hdiff : Differentiable ℝ (burgersCharMap u0 τ) := fun ξ ↦
    (hasDerivAt_burgersCharMap hu0 τ ξ).differentiableAt
  have hle : ∀ ξ, 1 - |τ| * L ≤ deriv (burgersCharMap u0 τ) ξ := fun ξ ↦ by
    rw [(hasDerivAt_burgersCharMap hu0 τ ξ).deriv]; exact (charMap_deriv_pos hL hτ ξ).1
  wlog h12 : ξ₁ ≤ ξ₂ generalizing ξ₁ ξ₂
  · simpa [abs_sub_comm] using this ξ₂ ξ₁ (le_of_not_ge h12)
  rw [abs_sub_comm ξ₁ ξ₂, abs_of_nonneg (sub_nonneg.mpr h12),
    abs_sub_comm (burgersCharMap u0 τ ξ₁),
    abs_of_nonneg (sub_nonneg.mpr ((strictMono_burgersCharMap hu0 hL hτ).monotone h12))]
  exact mul_sub_le_image_sub_of_le_deriv hdiff hle h12

theorem bijective_burgersCharMap {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {B L : ℝ}
    (hB : ∀ ξ, |u0 ξ| ≤ B) (hL : ∀ ξ, |deriv u0 ξ| ≤ L) {τ : ℝ} (hτ : |τ| * L < 1) :
    Function.Bijective (burgersCharMap u0 τ) := by
  refine ⟨(strictMono_burgersCharMap hu0 hL hτ).injective, fun x ↦ ?_⟩
  have hcont : Continuous (burgersCharMap u0 τ) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_burgersCharMap hu0 τ ξ).continuousAt
  have hbd : ∀ ξ, |τ * u0 ξ| ≤ |τ| * B := fun ξ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB ξ) (abs_nonneg τ)
  have hab : x - |τ| * B - 1 ≤ x + |τ| * B + 1 := by
    have : 0 ≤ |τ| * B := mul_nonneg (abs_nonneg τ) (le_trans (abs_nonneg _) (hB 0)); linarith
  have ha : burgersCharMap u0 τ (x - |τ| * B - 1) ≤ x := by
    rw [burgersCharMap_apply]; linarith [(abs_le.mp (hbd (x - |τ| * B - 1))).2]
  have hb : x ≤ burgersCharMap u0 τ (x + |τ| * B + 1) := by
    rw [burgersCharMap_apply]; linarith [(abs_le.mp (hbd (x + |τ| * B + 1))).1]
  exact (intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩).imp fun _ h ↦ h.2

theorem burgersCharMap_burgersCharMapInv {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {B L : ℝ}
    (hB : ∀ ξ, |u0 ξ| ≤ B) (hL : ∀ ξ, |deriv u0 ξ| ≤ L) {τ : ℝ} (hτ : |τ| * L < 1) (z : ℝ) :
    burgersCharMap u0 τ (burgersCharMapInv u0 τ z) = z :=
  Function.rightInverse_invFun (bijective_burgersCharMap hu0 hB hL hτ).surjective z

private lemma burgersCharMapInv_continuous {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {B L : ℝ}
    (hB : ∀ ξ, |u0 ξ| ≤ B) (hL : ∀ ξ, |deriv u0 ξ| ≤ L) {τ : ℝ} (hτ : |τ| * L < 1) :
    Continuous (burgersCharMapInv u0 τ) := by
  have hc : 0 < 1 - |τ| * L := (charMap_deriv_pos hL hτ 0).2
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε * (1 - |τ| * L), mul_pos hε hc, fun {y} hy ↦ ?_⟩
  have hlow := charMap_lower_bound hu0 hL hτ
    (burgersCharMapInv u0 τ y) (burgersCharMapInv u0 τ x)
  rw [burgersCharMap_burgersCharMapInv hu0 hB hL hτ y,
    burgersCharMap_burgersCharMapInv hu0 hB hL hτ x] at hlow
  rw [Real.dist_eq] at hy ⊢
  calc |burgersCharMapInv u0 τ y - burgersCharMapInv u0 τ x|
      = (1 - |τ| * L)⁻¹ *
          ((1 - |τ| * L) * |burgersCharMapInv u0 τ y - burgersCharMapInv u0 τ x|) := by
        field_simp [hc.ne']
    _ ≤ (1 - |τ| * L)⁻¹ * |y - x| := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc.le)
    _ < (1 - |τ| * L)⁻¹ * (ε * (1 - |τ| * L)) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hc)
    _ = ε := by field_simp [hc.ne']

private lemma burgersCharMapInv_hasDerivAt_space {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {B L : ℝ}
    (hB : ∀ ξ, |u0 ξ| ≤ B) (hL : ∀ ξ, |deriv u0 ξ| ≤ L) {τ : ℝ} (hτ : |τ| * L < 1) (z : ℝ) :
    HasDerivAt (burgersCharMapInv u0 τ) (1 + τ * deriv u0 (burgersCharMapInv u0 τ z))⁻¹ z := by
  have hne : 1 + τ * deriv u0 (burgersCharMapInv u0 τ z) ≠ 0 := by
    have h := charMap_deriv_pos hL hτ (burgersCharMapInv u0 τ z); linarith
  exact (hasDerivAt_burgersCharMap hu0 τ _).of_local_left_inverse
    (burgersCharMapInv_continuous hu0 hB hL hτ).continuousAt hne
    (Filter.Eventually.of_forall (burgersCharMap_burgersCharMapInv hu0 hB hL hτ))

private lemma burgersCharMapInv_hasDerivAt_time {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {B L : ℝ}
    (hB : ∀ ξ, |u0 ξ| ≤ B) (hL : ∀ ξ, |deriv u0 ξ| ≤ L) (hL0 : 0 ≤ L) {τ₀ : ℝ}
    (hτ₀ : |τ₀| * L < 1) (z : ℝ) :
    HasDerivAt (fun τ ↦ burgersCharMapInv u0 τ z)
      (-u0 (burgersCharMapInv u0 τ₀ z) / (1 + τ₀ * deriv u0 (burgersCharMapInv u0 τ₀ z))) τ₀ := by
  let ξ : ℝ → ℝ := fun τ ↦ burgersCharMapInv u0 τ z
  let ξ₀ := ξ τ₀; let d := 1 + τ₀ * deriv u0 ξ₀; let c₀ := 1 - |τ₀| * L
  have hd_pos : 0 < d := by have h := charMap_deriv_pos hL hτ₀ ξ₀; linarith
  have hc₀_pos : 0 < c₀ := (charMap_deriv_pos hL hτ₀ 0).2
  have hr_pos : 0 < c₀ / (L + 1) := div_pos hc₀_pos (by linarith)
  have hball : ∀ᶠ τ in nhds τ₀, |τ| * L < 1 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds τ₀ hr_pos) fun τ hτ ↦ ?_
    rw [Real.dist_eq] at hτ
    have h1 : |τ| ≤ |τ₀| + |τ - τ₀| := by
      calc |τ| = |τ₀ + (τ - τ₀)| := by ring_nf
        _ ≤ |τ₀| + |τ - τ₀| := abs_add_le _ _
    have h2 : |τ - τ₀| * L < c₀ := by
      calc |τ - τ₀| * L ≤ |τ - τ₀| * (L + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < c₀ / (L + 1) * (L + 1) := mul_lt_mul_of_pos_right hτ (by linarith)
        _ = c₀ := by field_simp [(by linarith : L + 1 ≠ 0)]
    calc |τ| * L ≤ (|τ₀| + |τ - τ₀|) * L := mul_le_mul_of_nonneg_right h1 hL0
      _ < |τ₀| * L + c₀ := by linarith
      _ = 1 := by dsimp [c₀]; ring
  have hchar_diff : ∀ᶠ τ in nhds τ₀,
      burgersCharMap u0 τ₀ (ξ τ) - burgersCharMap u0 τ₀ ξ₀ = -(τ - τ₀) * u0 (ξ τ) :=
    hball.mono fun τ hτ ↦ by
      have h1 := burgersCharMap_burgersCharMapInv hu0 hB hL hτ z
      have h2 := burgersCharMap_burgersCharMapInv hu0 hB hL hτ₀ z
      simp only [burgersCharMap_apply] at h1 h2 ⊢
      dsimp only [ξ, ξ₀] at h2 ⊢; linarith
  have hbigO : (fun τ ↦ ξ τ - ξ₀) =O[nhds τ₀] (fun τ ↦ τ - τ₀) := by
    refine Asymptotics.IsBigO.of_bound (B / c₀) (hchar_diff.mono fun τ hτ ↦ ?_)
    have hlow := charMap_lower_bound hu0 hL hτ₀ (ξ τ) ξ₀; rw [hτ, abs_mul, abs_neg] at hlow
    have hle : c₀ * |ξ τ - ξ₀| ≤ B * |τ - τ₀| := by nlinarith [hB (ξ τ), abs_nonneg (τ - τ₀)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |ξ τ - ξ₀| = c₀⁻¹ * (c₀ * |ξ τ - ξ₀|) := by field_simp [hc₀_pos.ne']
      _ ≤ c₀⁻¹ * (B * |τ - τ₀|) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc₀_pos.le)
      _ = B / c₀ * |τ - τ₀| := by ring
  have htend : Filter.Tendsto ξ (nhds τ₀) (nhds ξ₀) := by
    have h0 := hbigO.trans_tendsto
      ((continuous_id.sub continuous_const).tendsto' τ₀ 0 (sub_self τ₀))
    simpa [ξ₀] using h0.add_const ξ₀
  have ho_phi :
      (fun τ ↦ burgersCharMap u0 τ₀ (ξ τ) - burgersCharMap u0 τ₀ ξ₀ - d * (ξ τ - ξ₀)) =o[nhds τ₀]
        (fun τ ↦ τ - τ₀) := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm, d] using
      ((hasDerivAt_burgersCharMap hu0 τ₀ ξ₀).isLittleO.comp_tendsto htend).trans_isBigO hbigO
  have ho_u : (fun τ ↦ (τ - τ₀) * (u0 (ξ τ) - u0 ξ₀)) =o[nhds τ₀] (fun τ ↦ τ - τ₀) := by
    have hu_t : Filter.Tendsto (fun τ ↦ u0 (ξ τ) - u0 ξ₀) (nhds τ₀) (nhds 0) := by
      simpa using ((hu0.continuous.tendsto ξ₀).comp htend).sub_const (u0 ξ₀)
    simpa using (Asymptotics.isBigO_refl (fun τ ↦ τ - τ₀) (nhds τ₀)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 hu_t)
  rw [hasDerivAt_iff_isLittleO]
  refine ((ho_phi.add ho_u).const_mul_left (-d⁻¹)).congr'
    (hchar_diff.mono fun τ hτ ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [hτ]; simp only [smul_eq_mul]
  change -d⁻¹ * (-(τ - τ₀) * u0 (ξ τ) - d * (ξ τ - ξ₀) + (τ - τ₀) * (u0 (ξ τ) - u0 ξ₀)) =
    ξ τ - ξ₀ - (τ - τ₀) * (-u0 ξ₀ / d)
  field_simp [hd_pos.ne']; ring

theorem hasDerivAt_burgersCharSol_time {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {B L : ℝ}
    (hB : ∀ ξ, |u0 ξ| ≤ B) (hL : ∀ ξ, |deriv u0 ξ| ≤ L) (hL0 : 0 ≤ L) {τ : ℝ}
    (hτ : |τ| * L < 1) (z : ℝ) :
    HasDerivAt (fun s ↦ u0 (burgersCharMapInv u0 s z))
      (deriv u0 (burgersCharMapInv u0 τ z) *
        (-u0 (burgersCharMapInv u0 τ z) / (1 + τ * deriv u0 (burgersCharMapInv u0 τ z)))) τ :=
  (hu0.differentiable one_ne_zero _).hasDerivAt.comp τ
    (burgersCharMapInv_hasDerivAt_time hu0 hB hL hL0 hτ z)

theorem hasDerivAt_burgersCharSol_flux {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) {B L : ℝ}
    (hB : ∀ ξ, |u0 ξ| ≤ B) (hL : ∀ ξ, |deriv u0 ξ| ≤ L) {τ : ℝ}
    (hτ : |τ| * L < 1) (z : ℝ) :
    HasDerivAt (fun s ↦ burgersFlux (u0 (burgersCharMapInv u0 τ s)))
      (u0 (burgersCharMapInv u0 τ z) *
        (deriv u0 (burgersCharMapInv u0 τ z) *
          (1 + τ * deriv u0 (burgersCharMapInv u0 τ z))⁻¹)) z :=
  (hasDerivAt_burgersFlux _).comp z ((hu0.differentiable one_ne_zero _).hasDerivAt.comp z
    (burgersCharMapInv_hasDerivAt_space hu0 hB hL hτ z))

/-- Smooth initial condition $u_0(x) = \frac{1}{5} \sin x$ for 1D inviscid Burgers. -/
noncomputable def burgersSinInit (x : ℝ) : ℝ := (1 / 5 : ℝ) * Real.sin x

theorem burgersSinInit_def : burgersSinInit = fun x ↦ (1 / 5 : ℝ) * Real.sin x := rfl

@[grind =] theorem burgersSinInit_apply (x : ℝ) :
    burgersSinInit x = (1 / 5 : ℝ) * Real.sin x := rfl

private lemma contDiff_burgersSinInit : ContDiff ℝ 1 burgersSinInit :=
  contDiff_const.mul Real.contDiff_sin

private lemma abs_burgersSinInit_le (ξ : ℝ) : |burgersSinInit ξ| ≤ 1 / 5 := by
  rw [burgersSinInit_apply, abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_sin_le_one ξ]

private lemma deriv_burgersSinInit (ξ : ℝ) :
    deriv burgersSinInit ξ = (1 / 5 : ℝ) * Real.cos ξ :=
  (by simpa [burgersSinInit_def] using (Real.hasDerivAt_sin ξ).const_mul (1 / 5 : ℝ) :
    HasDerivAt burgersSinInit ((1 / 5 : ℝ) * Real.cos ξ) ξ).deriv

private lemma abs_deriv_burgersSinInit_le (ξ : ℝ) : |deriv burgersSinInit ξ| ≤ 1 / 5 := by
  rw [deriv_burgersSinInit, abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_cos_le_one ξ]

/-- Burgers characteristic map $\Phi_t(\xi) = \xi + t u_0(\xi)$ for
$u_0(\xi) = \frac{1}{5}\sin\xi$. -/
noncomputable def burgersChar (t ξ : ℝ) : ℝ := ξ + t * burgersSinInit ξ

theorem burgersChar_def (t : ℝ) : burgersChar t = fun ξ ↦ ξ + t * burgersSinInit ξ := rfl

@[grind =] theorem burgersChar_apply (t ξ : ℝ) :
    burgersChar t ξ = ξ + t * burgersSinInit ξ := rfl

theorem hasDerivAt_burgersChar (t ξ : ℝ) :
    HasDerivAt (burgersChar t) (1 + t * ((1 / 5 : ℝ) * Real.cos ξ)) ξ := by
  have h := hasDerivAt_burgersCharMap contDiff_burgersSinInit t ξ
  rwa [deriv_burgersSinInit] at h

/-- For `0 ≤ t < 5`, `1 - t / 5 ≤ deriv (burgersChar t) ξ` and `0 < 1 - t / 5`. -/
theorem deriv_burgersChar_ge {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t < 5) (ξ : ℝ) :
    1 - t / 5 ≤ deriv (burgersChar t) ξ ∧ 0 < 1 - t / 5 := by
  rw [(hasDerivAt_burgersChar t ξ).deriv]; exact ⟨by nlinarith [Real.neg_one_le_cos ξ], by linarith⟩

theorem strictMono_burgersChar {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t < 5) :
    StrictMono (burgersChar t) :=
  strictMono_burgersCharMap contDiff_burgersSinInit abs_deriv_burgersSinInit_le
    (by rw [abs_of_nonneg ht0]; linarith)

theorem bijective_burgersChar {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t < 5) :
    Function.Bijective (burgersChar t) :=
  bijective_burgersCharMap contDiff_burgersSinInit abs_burgersSinInit_le abs_deriv_burgersSinInit_le
    (by rw [abs_of_nonneg ht0]; linarith)

/-- Characteristic inverse map $\xi = \Phi_t^{-1}(x)$ for `burgersChar t`. -/
noncomputable def burgersCharInv (t x : ℝ) : ℝ := Function.invFun (burgersChar t) x

theorem burgersCharInv_def (t : ℝ) :
    burgersCharInv t = Function.invFun (burgersChar t) := rfl

@[grind =] theorem burgersCharInv_apply (t x : ℝ) :
    burgersCharInv t x = Function.invFun (burgersChar t) x := rfl

theorem burgersChar_burgersCharInv {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t < 5) (x : ℝ) :
    burgersChar t (burgersCharInv t x) = x :=
  burgersCharMap_burgersCharMapInv contDiff_burgersSinInit abs_burgersSinInit_le
    abs_deriv_burgersSinInit_le (by rw [abs_of_nonneg ht0]; linarith) x

theorem burgersCharInv_burgersChar {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t < 5) (ξ : ℝ) :
    burgersCharInv t (burgersChar t ξ) = ξ :=
  Function.leftInverse_invFun (bijective_burgersChar ht0 ht5).injective ξ

/-- Smooth characteristic solution $u(x, t) = u_0(\Phi_t^{-1}(x))$ on $\mathbb{R} \times [0, 5)$. -/
noncomputable def burgersSinSol (x t : ℝ) : ℝ := burgersSinInit (burgersCharInv t x)

theorem burgersSinSol_def :
    burgersSinSol = fun x t ↦ burgersSinInit (burgersCharInv t x) := rfl

@[grind =] theorem burgersSinSol_apply (x t : ℝ) :
    burgersSinSol x t = burgersSinInit (burgersCharInv t x) := rfl

@[simp] theorem burgersSinSol_zero (x : ℝ) : burgersSinSol x 0 = burgersSinInit x := by
  have h0 : burgersCharInv 0 x = x := by
    simpa [burgersChar_apply] using burgersCharInv_burgersChar le_rfl (by norm_num) x
  rw [burgersSinSol_apply, h0]

/-- Exact PDE satisfaction $\partial_t u + \partial_x (u^2 / 2) = 0$ on
$\mathbb{R} \times [0, 5)$. -/
theorem burgersSinSol_satisfies_pde {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t < 5) (x : ℝ) :
    deriv (burgersSinSol x) t + deriv (fun s ↦ burgersFlux (burgersSinSol s t)) x = 0 := by
  have ht_abs : |t| * (1 / 5 : ℝ) < 1 := by rw [abs_of_nonneg ht0]; linarith
  have ht : HasDerivAt (burgersSinSol x) _ t := hasDerivAt_burgersCharSol_time
    contDiff_burgersSinInit abs_burgersSinInit_le abs_deriv_burgersSinInit_le
    (by norm_num) ht_abs x
  have hx : HasDerivAt (fun s ↦ burgersFlux (burgersSinSol s t)) _ x :=
    hasDerivAt_burgersCharSol_flux contDiff_burgersSinInit abs_burgersSinInit_le
      abs_deriv_burgersSinInit_le ht_abs x
  rw [ht.deriv, hx.deriv]; ring

/-- Critical shock breakdown at `(π, 5)`: $\Phi_5'(\pi) = 0$. -/
theorem deriv_burgersChar_critical : deriv (burgersChar 5) Real.pi = 0 := by
  rw [(hasDerivAt_burgersChar 5 Real.pi).deriv, Real.cos_pi]; norm_num

/-- Characteristic overturning past critical time `t_c = 5`: for `5 < t`,
$\Phi_t'(\pi) < 0$. -/
theorem deriv_burgersChar_neg_of_five_lt {t : ℝ} (ht : 5 < t) :
    deriv (burgersChar t) Real.pi < 0 := by
  rw [(hasDerivAt_burgersChar t Real.pi).deriv, Real.cos_pi]; linarith

/-- Smoothness at paper evaluation times `t = 2`, `t = 4.5` vs shock crossing at `t = 8`. -/
theorem burgers_eval_times_witness (x : ℝ) :
    (deriv (burgersSinSol x) 2 + deriv (fun s ↦ burgersFlux (burgersSinSol s 2)) x = 0) ∧
      (deriv (burgersSinSol x) (9 / 2) +
        deriv (fun s ↦ burgersFlux (burgersSinSol s (9 / 2))) x = 0) ∧
      deriv (burgersChar 8) Real.pi < 0 :=
  ⟨burgersSinSol_satisfies_pde (by norm_num) (by norm_num) x,
    burgersSinSol_satisfies_pde (by norm_num) (by norm_num) x,
    deriv_burgersChar_neg_of_five_lt (by norm_num)⟩

end Burgers1D

/-! ### 3. Non-Convex Buckley–Leverett Flux (Section 8.4) -/

section BuckleyLeverett

/-- Buckley–Leverett two-phase fractional flow flux $f(u) = \frac{4 u^2}{4 u^2 + (1 - u)^2}$. -/
noncomputable def buckleyLeverettFlux (u : ℝ) : ℝ := 4 * u ^ 2 / (4 * u ^ 2 + (1 - u) ^ 2)

theorem buckleyLeverettFlux_def :
    buckleyLeverettFlux = fun u ↦ 4 * u ^ 2 / (4 * u ^ 2 + (1 - u) ^ 2) := rfl

@[grind =] theorem buckleyLeverettFlux_apply (u : ℝ) :
    buckleyLeverettFlux u = 4 * u ^ 2 / (4 * u ^ 2 + (1 - u) ^ 2) := rfl

@[simp] theorem buckleyLeverettFlux_zero : buckleyLeverettFlux 0 = 0 := by
  simp [buckleyLeverettFlux_apply]

@[simp] theorem buckleyLeverettFlux_one : buckleyLeverettFlux 1 = 1 := by
  simp [buckleyLeverettFlux_apply]

/-- Denominator lower bound `4 / 5 ≤ 4 * u ^ 2 + (1 - u) ^ 2` for all `u : ℝ`. -/
theorem four_fifths_le_buckleyLeverett_denom (u : ℝ) :
    (4 / 5 : ℝ) ≤ 4 * u ^ 2 + (1 - u) ^ 2 := by
  have hsq : 0 ≤ 5 * (u - 1 / 5) ^ 2 := by positivity
  linarith

private lemma buckleyLeverett_denom_eq (u : ℝ) :
    4 * u ^ 2 + (1 - u) ^ 2 = 5 * u ^ 2 - 2 * u + 1 := by ring

private lemma buckleyLeverett_denom_pos (u : ℝ) : 0 < 5 * u ^ 2 - 2 * u + 1 := by
  have h := four_fifths_le_buckleyLeverett_denom u; rw [buckleyLeverett_denom_eq] at h; linarith

/-- Exact first derivative of `buckleyLeverettFlux` on `ℝ`. -/
theorem hasDerivAt_buckleyLeverettFlux (u : ℝ) :
    HasDerivAt buckleyLeverettFlux (8 * u * (1 - u) / (5 * u ^ 2 - 2 * u + 1) ^ 2) u := by
  have hD_pos := buckleyLeverett_denom_pos u
  have hnum : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (8 * u) u :=
    (((hasDerivAt_id' u).fun_pow 2).const_mul 4).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - u)) u :=
    (((hasDerivAt_id' u).const_sub 1).fun_pow 2).congr_deriv (by ring)
  refine (hnum.fun_div (hnum.fun_add h2)
    (by rw [buckleyLeverett_denom_eq]; exact hD_pos.ne')).congr_deriv ?_
  rw [buckleyLeverett_denom_eq]; field_simp [hD_pos.ne']; ring

theorem deriv_buckleyLeverettFlux (u : ℝ) :
    deriv buckleyLeverettFlux u = 8 * u * (1 - u) / (5 * u ^ 2 - 2 * u + 1) ^ 2 :=
  (hasDerivAt_buckleyLeverettFlux u).deriv

/-- `buckleyLeverettFlux` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_buckleyLeverettFlux :
    StrictMonoOn buckleyLeverettFlux (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_buckleyLeverettFlux u).continuousAt).continuousOn fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [deriv_buckleyLeverettFlux]
  exact div_pos (mul_pos (mul_pos (by norm_num) hu.1) (sub_pos.mpr hu.2))
    (sq_pos_of_pos (buckleyLeverett_denom_pos u))

/-- Exact second derivative of `buckleyLeverettFlux` on `ℝ`. -/
theorem hasDerivAt_deriv_buckleyLeverettFlux (u : ℝ) :
    HasDerivAt (deriv buckleyLeverettFlux)
      (8 * (10 * u ^ 3 - 15 * u ^ 2 + 1) / (5 * u ^ 2 - 2 * u + 1) ^ 3) u := by
  rw [show deriv buckleyLeverettFlux =
    fun x ↦ 8 * x * (1 - x) / (5 * x ^ 2 - 2 * x + 1) ^ 2 from funext deriv_buckleyLeverettFlux]
  have hD_pos := buckleyLeverett_denom_pos u
  have hnum : HasDerivAt (fun x : ℝ ↦ 8 * x * (1 - x)) (8 * (1 - 2 * u)) u :=
    (((hasDerivAt_id' u).const_mul 8).fun_mul ((hasDerivAt_id' u).const_sub 1)).congr_deriv
      (by ring)
  have hD : HasDerivAt (fun x : ℝ ↦ 5 * x ^ 2 - 2 * x + 1) (10 * u - 2) u :=
    (((((hasDerivAt_id' u).fun_pow 2).const_mul 5).fun_sub
      ((hasDerivAt_id' u).const_mul 2)).add_const 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ (5 * x ^ 2 - 2 * x + 1) ^ 2)
      (2 * (5 * u ^ 2 - 2 * u + 1) * (10 * u - 2)) u := (hD.fun_pow 2).congr_deriv (by ring)
  refine (hnum.fun_div hden (pow_ne_zero 2 hD_pos.ne')).congr_deriv ?_
  field_simp [hD_pos.ne']; ring

theorem deriv2_buckleyLeverettFlux (u : ℝ) :
    deriv^[2] buckleyLeverettFlux u =
      8 * (10 * u ^ 3 - 15 * u ^ 2 + 1) / (5 * u ^ 2 - 2 * u + 1) ^ 3 :=
  (hasDerivAt_deriv_buckleyLeverettFlux u).deriv

private noncomputable def buckCubic (u : ℝ) : ℝ := 10 * u ^ 3 - 15 * u ^ 2 + 1

private lemma buckCubic_strictAntiOn : StrictAntiOn buckCubic (Set.Icc (0 : ℝ) 1) := by
  have hder : ∀ u : ℝ, HasDerivAt buckCubic (30 * u * (u - 1)) u := fun u ↦
    (((((hasDerivAt_id' u).fun_pow 3).const_mul 10).fun_sub
      (((hasDerivAt_id' u).fun_pow 2).const_mul 15)).add_const 1).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun u ↦ (hder u).continuousAt).continuousOn fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hder u).deriv]; nlinarith [hu.1, hu.2]

private lemma deriv2_buckleyLeverettFlux_iff_buckCubic (u : ℝ) :
    deriv^[2] buckleyLeverettFlux u = 0 ↔ buckCubic u = 0 := by
  rw [deriv2_buckleyLeverettFlux, div_eq_zero_iff]
  simp [buckCubic, pow_ne_zero 3 (buckleyLeverett_denom_pos u).ne']

/-- Unique inflection point `uBuck ∈ (0, 1)` of the Buckley–Leverett flux. -/
theorem existsUnique_buckleyLeverett_inflection :
    ∃! uBuck ∈ Set.Ioo (0 : ℝ) 1, deriv^[2] buckleyLeverettFlux uBuck = 0 := by
  have hcont : ContinuousOn (fun u ↦ -buckCubic u) (Set.Icc (1 / 4 : ℝ) (1 / 3)) :=
    (show Continuous buckCubic from by unfold buckCubic; fun_prop).neg.continuousOn
  have h14 : (fun u ↦ -buckCubic u) (1 / 4) ≤ 0 := by dsimp; rw [buckCubic]; norm_num
  have h13 : 0 ≤ (fun u ↦ -buckCubic u) (1 / 3) := by dsimp; rw [buckCubic]; norm_num
  obtain ⟨u, hu_mem, hu_neg⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)
    hcont ⟨h14, h13⟩
  have hu0 : buckCubic u = 0 := by dsimp only at hu_neg; linarith
  have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
  refine ⟨u, ⟨hu_Ioo, (deriv2_buckleyLeverettFlux_iff_buckCubic u).mpr hu0⟩,
    fun v ⟨hv_Ioo, hv⟩ ↦ ?_⟩
  have hv0 := (deriv2_buckleyLeverettFlux_iff_buckCubic v).mp hv
  rcases lt_trichotomy v u with hlt | heq | hgt
  · exact absurd (buckCubic_strictAntiOn (Set.Ioo_subset_Icc_self hv_Ioo)
      (Set.Ioo_subset_Icc_self hu_Ioo) hlt) (by linarith)
  · exact heq
  · exact absurd (buckCubic_strictAntiOn (Set.Ioo_subset_Icc_self hu_Ioo)
      (Set.Ioo_subset_Icc_self hv_Ioo) hgt) (by linarith)

/-- Canonical Buckley–Leverett inflection point `uBuck ∈ (0, 1)` where `f''(uBuck) = 0`. -/
noncomputable def buckleyLeverettInflection : ℝ :=
  existsUnique_buckleyLeverett_inflection.exists.choose

theorem buckleyLeverettInflection_mem_Ioo : buckleyLeverettInflection ∈ Set.Ioo (0 : ℝ) 1 :=
  existsUnique_buckleyLeverett_inflection.exists.choose_spec.1

theorem deriv2_buckleyLeverettFlux_inflection :
    deriv^[2] buckleyLeverettFlux buckleyLeverettInflection = 0 :=
  existsUnique_buckleyLeverett_inflection.exists.choose_spec.2

/-- Bounds `1 / 4 < uBuck < 1 / 3` and strict convexity/concavity splitting for any `uBuck ∈ (0, 1)`
with `deriv^[2] buckleyLeverettFlux uBuck = 0`. -/
theorem buckleyLeverett_inflection_bounds_and_convexity {uBuck : ℝ}
    (hu : uBuck ∈ Set.Ioo (0 : ℝ) 1) (h0 : deriv^[2] buckleyLeverettFlux uBuck = 0) :
    (1 / 4 : ℝ) < uBuck ∧ uBuck < 1 / 3 ∧
      StrictConvexOn ℝ (Set.Icc (0 : ℝ) uBuck) buckleyLeverettFlux ∧
      StrictConcaveOn ℝ (Set.Icc uBuck (1 : ℝ)) buckleyLeverettFlux := by
  have hcub := (deriv2_buckleyLeverettFlux_iff_buckCubic uBuck).mp h0
  have hu_mem := Set.Ioo_subset_Icc_self hu
  have h14 : (1 / 4 : ℝ) < uBuck := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · have : buckCubic (1 / 4) = 0 := heq ▸ hcub; rw [buckCubic] at this; norm_num at this
    · have := buckCubic_strictAntiOn hu_mem (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1) hlt
      have hv : buckCubic (1 / 4) = 7 / 32 := by rw [buckCubic]; norm_num
      linarith
  have h13 : uBuck < 1 / 3 := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · have : buckCubic (1 / 3) = 0 := heq.symm ▸ hcub; rw [buckCubic] at this; norm_num at this
    · have := buckCubic_strictAntiOn (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc 0 1) hu_mem hlt
      have hv : buckCubic (1 / 3) = -8 / 27 := by rw [buckCubic]; norm_num
      linarith
  have hcont : Continuous buckleyLeverettFlux :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_buckleyLeverettFlux x).continuousAt
  refine ⟨h14, h13, ?_, ?_⟩
  · refine strictConvexOn_of_deriv2_pos (convex_Icc 0 uBuck) hcont.continuousOn fun u hmem ↦ ?_
    rw [interior_Icc] at hmem; rw [deriv2_buckleyLeverettFlux]
    have hgt : 0 < buckCubic u := by
      rw [← hcub]; exact buckCubic_strictAntiOn ⟨hmem.1.le, (hmem.2.trans hu.2).le⟩ hu_mem hmem.2
    exact div_pos (mul_pos (by norm_num) hgt) (pow_pos (buckleyLeverett_denom_pos u) 3)
  · refine strictConcaveOn_of_deriv2_neg (convex_Icc uBuck 1) hcont.continuousOn fun u hmem ↦ ?_
    rw [interior_Icc] at hmem; rw [deriv2_buckleyLeverettFlux]
    have hlt : buckCubic u < 0 := by
      rw [← hcub]; exact buckCubic_strictAntiOn hu_mem ⟨(hu.1.trans hmem.1).le, hmem.2.le⟩ hmem.1
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hlt)
      (pow_pos (buckleyLeverett_denom_pos u) 3)

theorem buckleyLeverettInflection_bounds :
    (1 / 4 : ℝ) < buckleyLeverettInflection ∧ buckleyLeverettInflection < 1 / 3 :=
  let h := buckleyLeverett_inflection_bounds_and_convexity
    buckleyLeverettInflection_mem_Ioo deriv2_buckleyLeverettFlux_inflection
  ⟨h.1, h.2.1⟩

/-- `buckleyLeverettFlux` is strictly convex on `[0, buckleyLeverettInflection]`. -/
theorem strictConvexOn_buckleyLeverettFlux :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) buckleyLeverettInflection) buckleyLeverettFlux :=
  (buckleyLeverett_inflection_bounds_and_convexity
    buckleyLeverettInflection_mem_Ioo deriv2_buckleyLeverettFlux_inflection).2.2.1

/-- `buckleyLeverettFlux` is strictly concave on `[buckleyLeverettInflection, 1]`. -/
theorem strictConcaveOn_buckleyLeverettFlux :
    StrictConcaveOn ℝ (Set.Icc buckleyLeverettInflection (1 : ℝ)) buckleyLeverettFlux :=
  (buckleyLeverett_inflection_bounds_and_convexity
    buckleyLeverettInflection_mem_Ioo deriv2_buckleyLeverettFlux_inflection).2.2.2

/-- Buckley–Leverett unit-step initial saturation $u(x, 0) = 1_{[-1/2, 0]}(x)$. -/
noncomputable def buckleyLeverettInit (x : ℝ) : ℝ :=
  if (-1 / 2 : ℝ) ≤ x ∧ x ≤ 0 then 1 else 0

theorem buckleyLeverettInit_def :
    buckleyLeverettInit = fun x ↦ if (-1 / 2 : ℝ) ≤ x ∧ x ≤ 0 then 1 else 0 := rfl

@[grind =] theorem buckleyLeverettInit_apply (x : ℝ) :
    buckleyLeverettInit x = if (-1 / 2 : ℝ) ≤ x ∧ x ≤ 0 then 1 else 0 := rfl

/-- Range containment `buckleyLeverettInit x ∈ [0, 1]` for all `x : ℝ`. -/
theorem buckleyLeverettInit_mem_Icc (x : ℝ) :
    buckleyLeverettInit x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [buckleyLeverettInit_apply]; split_ifs <;> norm_num

end BuckleyLeverett

/-! ### 4. 1D Euler Smooth Density Wave and Riemann State Positivity (Section 9) -/

section Euler1DBenchmarks

/-- Smooth 1D Euler density-wave profile $\rho(x, t) = 1 + \frac{1}{2} \sin(2\pi(x - t))$. -/
noncomputable def euler1DSmoothDensity (x t : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * (x - t))

theorem euler1DSmoothDensity_def :
    euler1DSmoothDensity = fun x t ↦ 1 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * (x - t)) := rfl

@[grind =] theorem euler1DSmoothDensity_apply (x t : ℝ) :
    euler1DSmoothDensity x t = 1 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * (x - t)) := rfl

theorem euler1DSmoothDensity_pos (x t : ℝ) : 0 < euler1DSmoothDensity x t := by
  rw [euler1DSmoothDensity_apply]; linarith [Real.neg_one_le_sin (2 * Real.pi * (x - t))]

/-- Conserved 1D Euler density-wave state $U(x, t)$ with $v = 1$, $p = 1$. -/
noncomputable def euler1DSmoothState (γ x t : ℝ) : Fin 3 → ℝ :=
  euler1DConserved γ (euler1DSmoothDensity x t) 1 1

theorem euler1DSmoothState_def (γ x t : ℝ) :
    euler1DSmoothState γ x t = euler1DConserved γ (euler1DSmoothDensity x t) 1 1 := rfl

@[grind =] theorem euler1DSmoothState_apply (γ x t : ℝ) (i : Fin 3) :
    euler1DSmoothState γ x t i =
      euler1DConserved γ (euler1DSmoothDensity x t) 1 1 i := rfl

/-- Exact 1D Euler PDE satisfaction for the smooth density wave (`1 < γ`). -/
theorem euler1DSmoothState_satisfies_pde {γ : ℝ} (hγ : 1 < γ) (x t : ℝ) (i : Fin 3) :
    deriv (fun τ ↦ euler1DSmoothState γ x τ i) t +
      deriv (fun s ↦ euler1DFlux γ (euler1DSmoothState γ s t) i) x = 0 := by
  have hflux : ∀ s : ℝ, euler1DFlux γ (euler1DSmoothState γ s t) =
      euler1DFluxPrim γ (euler1DSmoothDensity s t) 1 1 := fun s ↦
    euler1DFlux_conserved_eq_prim (euler1DSmoothDensity_pos s t).ne' hγ.ne' 1 1
  simp_rw [hflux]
  set θ := 2 * Real.pi * (x - t); set c := Real.pi * Real.cos θ
  have ht_lin : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * (x - τ)) (-(2 * Real.pi)) t := by
    simpa using ((hasDerivAt_id' t).const_sub x).const_mul (2 * Real.pi)
  have hx_lin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (s - t)) (2 * Real.pi) x := by
    simpa using ((hasDerivAt_id' x).sub_const t).const_mul (2 * Real.pi)
  have hρ_t : HasDerivAt (fun τ ↦ euler1DSmoothDensity x τ) (-c) t :=
    ((ht_lin.sin.const_mul (1 / 2 : ℝ)).const_add 1).congr_deriv (by dsimp [c]; ring)
  have hρ_x : HasDerivAt (fun s ↦ euler1DSmoothDensity s t) c x :=
    ((hx_lin.sin.const_mul (1 / 2 : ℝ)).const_add 1).congr_deriv (by dsimp [c]; ring)
  have h0 : deriv (fun τ ↦ euler1DSmoothState γ x τ 0) t +
      deriv (fun s ↦ euler1DFluxPrim γ (euler1DSmoothDensity s t) 1 1 0) x = 0 := by
    have ht : HasDerivAt (fun τ ↦ euler1DSmoothState γ x τ 0) (-c) t := hρ_t
    have hx : HasDerivAt (fun s ↦ euler1DFluxPrim γ (euler1DSmoothDensity s t) 1 1 0) (c * 1) x :=
      hρ_x.mul_const 1
    rw [ht.deriv, hx.deriv]; ring
  have h1 : deriv (fun τ ↦ euler1DSmoothState γ x τ 1) t +
      deriv (fun s ↦ euler1DFluxPrim γ (euler1DSmoothDensity s t) 1 1 1) x = 0 := by
    have ht : HasDerivAt (fun τ ↦ euler1DSmoothState γ x τ 1) ((-c) * 1) t := hρ_t.mul_const 1
    have hx : HasDerivAt (fun s ↦ euler1DFluxPrim γ (euler1DSmoothDensity s t) 1 1 1)
        (c * (1 ^ 2 : ℝ)) x := (hρ_x.mul_const (1 ^ 2 : ℝ)).const_add 1
    rw [ht.deriv, hx.deriv]; ring
  have h2 : deriv (fun τ ↦ euler1DSmoothState γ x τ 2) t +
      deriv (fun s ↦ euler1DFluxPrim γ (euler1DSmoothDensity s t) 1 1 2) x = 0 := by
    have ht : HasDerivAt (fun τ ↦ euler1DSmoothState γ x τ 2) ((1 / 2 : ℝ) * (-c) * 1 ^ 2) t :=
      ((hρ_t.const_mul (1 / 2 : ℝ)).mul_const (1 ^ 2 : ℝ)).const_add (1 / (γ - 1))
    have hx : HasDerivAt (fun s ↦ euler1DFluxPrim γ (euler1DSmoothDensity s t) 1 1 2)
        ((1 / 2 : ℝ) * c * 1 ^ 2 * 1) x :=
      (((hρ_x.const_mul (1 / 2 : ℝ)).mul_const (1 ^ 2 : ℝ)).const_add
        (1 / (γ - 1)) |>.add_const 1).mul_const 1
    rw [ht.deriv, hx.deriv]; ring
  fin_cases i <;> assumption

/-- Sod shock tube initial primitive state `(ρ, v, p)` (`\label{eq:sod}`). -/
noncomputable def sodInit (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < 1 / 2 then (1, 0, 1) else (0.125, 0, 0.1)

/-- Lax shock tube initial primitive state `(ρ, v, p)`. -/
noncomputable def laxInit (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < 0 then (0.445, 0.698, 3.528) else (0.5, 0, 0.571)

/-- Shu–Osher shock–entropy wave initial primitive state `(ρ, v, p)` (`\label{eq:shuosher}`). -/
noncomputable def shuOsherInit (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < -4 then (3.857143, 2.629369, 10.333333) else (1 + 0.2 * Real.sin (5 * x), 0, 1)

/-- Woodward–Colella blast wave initial primitive state `(ρ, v, p)`. -/
noncomputable def blastWaveInit (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < 0.1 then (1, 0, 1000) else if x < 0.9 then (1, 0, 0.01) else (1, 0, 100)

/-- Stationary contact discontinuity initial primitive state `(ρ, v, p)`. -/
noncomputable def stationaryContactInit (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < 1 / 2 then (1, 0, 1) else (2, 0, 1)

/-- Toro Test 5 initial primitive state `(ρ, v, p)`. -/
noncomputable def toroTest5Init (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < 0.8 then (1, -19.59745, 1000) else (1, -19.59745, 0.01)

/-- Strict density and pressure positivity (`0 < ρ`, `0 < p`) for Sod, Lax, Shu–Osher, blast wave,
stationary contact, and Toro Test 5 initial states everywhere on `ℝ`. -/
theorem riemann_benchmarks_pos (x : ℝ) :
    (0 < (sodInit x).1 ∧ 0 < (sodInit x).2.2) ∧ (0 < (laxInit x).1 ∧ 0 < (laxInit x).2.2) ∧
      (0 < (shuOsherInit x).1 ∧ 0 < (shuOsherInit x).2.2) ∧
      (0 < (blastWaveInit x).1 ∧ 0 < (blastWaveInit x).2.2) ∧
      (0 < (stationaryContactInit x).1 ∧ 0 < (stationaryContactInit x).2.2) ∧
      (0 < (toroTest5Init x).1 ∧ 0 < (toroTest5Init x).2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [sodInit]; split_ifs <;> norm_num
  · dsimp [laxInit]; split_ifs <;> norm_num
  · dsimp [shuOsherInit]; split_ifs
    · norm_num
    · exact ⟨by linarith [Real.neg_one_le_sin (5 * x)], one_pos⟩
  · dsimp [blastWaveInit]; split_ifs <;> norm_num
  · dsimp [stationaryContactInit]; split_ifs <;> norm_num
  · dsimp [toroTest5Init]; split_ifs <;> norm_num

end Euler1DBenchmarks

end Papers.arxiv_2207_02954
