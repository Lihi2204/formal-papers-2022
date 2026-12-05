module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georges Bastin, Jean-Michel Coron, Amaury
   Hayat, "Diffusion and robustness of boundary feedback stabilization of hyperbolic systems",
   arXiv:2212.04879, https://arxiv.org/abs/2212.04879, DOI:
   https://doi.org/10.1007/s00498-022-00335-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2212_04879.ViscousTransfer

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Viscous PDE/ODE Boundary-Value Reduction, Closed-Loop Spectrum, and Maximal Spectral Abscissa

Lean 4 formalization under standard Lean axioms of the time-domain advection-diffusion open-loop
and closed-loop systems, the exact frequency-domain spatial ODE boundary-value reduction, the
closed-loop characteristic spectra $\mathcal{S}_{\eta,\varepsilon}$ and $\mathcal{S}_\eta$, high-
frequency decay of $f_{\eta,\varepsilon}(s)$ in right half-planes, and nonemptiness, compactness,
boundedness above, and maximum attainment for the maximal spectral abscissas
$\sigma_{\eta,\varepsilon}$ and $\sigma_\eta$ from Georges Bastin, Jean-Michel Coron, and Amaury
Hayat, *Diffusion and robustness of boundary feedback stabilization of hyperbolic systems*
(`arXiv:2212.04879v1`, Section 3, Section 4 setup, and Section 5 setup).

## Main declarations

- `Papers.arxiv_2212_04879.SatisfiesAdvectionDiffusionPDE`,
  `Papers.arxiv_2212_04879.IsOpenLoopViscousSolution`,
  `Papers.arxiv_2212_04879.IsClosedLoopViscousSolution`: time-domain open-loop and delayed
  dead-beat closed-loop advection-diffusion systems.
- `Papers.arxiv_2212_04879.SatisfiesFreqViscousBVP`,
  `Papers.arxiv_2212_04879.freqViscousBasisSol`, `Papers.arxiv_2212_04879.freqViscousSol`,
  `Papers.arxiv_2212_04879.satisfiesFreqViscousBVP_freqViscousSol`,
  `Papers.arxiv_2212_04879.SatisfiesFreqViscousBVP.eq_freqViscousSol`,
  `Papers.arxiv_2212_04879.SatisfiesFreqViscousBVP.apply_zero_eq`,
  `Papers.arxiv_2212_04879.SatisfiesFreqViscousBVP.apply_one_eq_viscousTransfer_mul`: existence,
  uniqueness, and boundary-transfer equivalence for the frequency-domain viscous ODE BVP.
- `Papers.arxiv_2212_04879.viscousClosedLoopSpectrum`,
  `Papers.arxiv_2212_04879.viscousMaxAbscissa`, `Papers.arxiv_2212_04879.unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.unperturbedMaxAbscissa`,
  `Papers.arxiv_2212_04879.IsClosedLoopFreqSolution`,
  `Papers.arxiv_2212_04879.mem_viscousClosedLoopSpectrum_iff_exists_closedLoopFreqSolution`:
  closed-loop spectra, maximal spectral abscissas, and BVP eigenvalue equivalence.
- `Papers.arxiv_2212_04879.tendsto_cSqrt_viscousDisc_re_atTop`,
  `Papers.arxiv_2212_04879.tendsto_norm_viscousTransferDenom_atTop`,
  `Papers.arxiv_2212_04879.tendsto_viscousTransfer_nhds_zero_of_norm_atTop`,
  `Papers.arxiv_2212_04879.exists_norm_bound_viscousClosedLoopSpectrum`,
  `Papers.arxiv_2212_04879.isCompact_viscousClosedLoopSpectrum_inter_re_ge`,
  `Papers.arxiv_2212_04879.nonempty_viscousClosedLoopSpectrum`,
  `Papers.arxiv_2212_04879.bddAbove_re_viscousClosedLoopSpectrum`,
  `Papers.arxiv_2212_04879.isGreatest_re_viscousClosedLoopSpectrum`,
  `Papers.arxiv_2212_04879.viscousMaxAbscissa_le_iff`,
  `Papers.arxiv_2212_04879.lt_viscousMaxAbscissa_iff`: high-frequency decay and well-posedness
  of the maximal spectral abscissa.

## Source correspondence

- `arxiv-2022-12-09.tex` (`arXiv:2212.04879v1`):
  - Section 3 (`\label{sectionopenloop}`, lines 241–301): `\eqref{unsys}`, `\eqref{fsys}`,
    `\eqref{solution}`, `\eqref{fsystf}`.
  - Section 4 setup (`\label{sectionclosedloop}`, lines 320–361): `\eqref{dbcontrol}`,
    `\eqref{funsys}`, `\eqref{charac}`, lines 344–350, and double-root note at line 402
    (`unperturbedTransfer_neg_inv_four_eta`, `neg_half_notMem_unperturbedSpectrum_half`,
    `not_exists_closedLoopFreqSolution_neg_half_half`).
  - Section 5 setup (`\label{sectionrobustness}`, lines 582–626): `\eqref{epsys}`,
    `\eqref{dbcontroleps}`, `\eqref{charac4}`, lines 618–625.
-/

public section

namespace Papers.arxiv_2212_04879

/-! ### Time-domain advection-diffusion PDE and open/closed-loop systems -/

/-- A function $y : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (with arguments $(t, x)$) satisfies
the one-dimensional advection-diffusion equation
$\partial_t y + v \partial_x y - \eta \partial_{xx} y = 0$ with joint differentiability in $(t, x)$
and $C^2$ spatial regularity at each time $t$. -/
def SatisfiesAdvectionDiffusionPDE (η v : ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  Differentiable ℝ (Function.uncurry y) ∧
    (∀ t : ℝ, ContDiff ℝ 2 (y t)) ∧
    ∀ t x : ℝ, deriv (fun τ ↦ y τ x) t + v * deriv (y t) x - η * deriv (deriv (y t)) x = 0

/-- Unfolding equation for `SatisfiesAdvectionDiffusionPDE`. -/
theorem satisfiesAdvectionDiffusionPDE_def (η v : ℝ) (y : ℝ → ℝ → ℝ) :
    SatisfiesAdvectionDiffusionPDE η v y =
      (Differentiable ℝ (Function.uncurry y) ∧
        (∀ t : ℝ, ContDiff ℝ 2 (y t)) ∧
        ∀ t x : ℝ, deriv (fun τ ↦ y τ x) t + v * deriv (y t) x -
          η * deriv (deriv (y t)) x = 0) := by rfl

/-- Any real exponential mode $y(t, x) = c e^{\sigma t + \lambda x}$ whose exponent satisfies the
dispersion relation $\eta \lambda^2 - v \lambda - \sigma = 0$ solves
`SatisfiesAdvectionDiffusionPDE η v`. -/
theorem satisfiesAdvectionDiffusionPDE_exp_mode (η v c σ lam : ℝ)
    (hdisp : η * lam ^ 2 - v * lam - σ = 0) :
    SatisfiesAdvectionDiffusionPDE η v (fun t x ↦ c * Real.exp (σ * t + lam * x)) := by
  have hlin_x (a t ξ : ℝ) : HasDerivAt (fun u ↦ a * Real.exp (σ * t + lam * u))
      (a * lam * Real.exp (σ * t + lam * ξ)) ξ := by
    have hd : HasDerivAt (fun u ↦ a * Real.exp (σ * t + lam * u))
        (a * (Real.exp (σ * t + lam * ξ) * (0 + lam * 1))) ξ :=
      ((Real.hasDerivAt_exp _).comp ξ
        ((hasDerivAt_const ξ (σ * t)).add ((hasDerivAt_id ξ).const_mul lam))).const_mul a
    rw [show a * lam * Real.exp (σ * t + lam * ξ) =
      a * (Real.exp (σ * t + lam * ξ) * (0 + lam * 1)) by ring]
    exact hd
  refine ⟨(differentiable_const c).mul (Real.differentiable_exp.comp
      (((differentiable_const σ).mul differentiable_fst).add
        ((differentiable_const lam).mul differentiable_snd))),
    fun _ ↦ contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))), fun t x ↦ ?_⟩
  have hdt : deriv (fun τ ↦ c * Real.exp (σ * τ + lam * x)) t =
      c * σ * Real.exp (σ * t + lam * x) := by
    have hd : HasDerivAt (fun τ ↦ c * Real.exp (σ * τ + lam * x))
        (c * (Real.exp (σ * t + lam * x) * (σ * 1 + 0))) t :=
      ((Real.hasDerivAt_exp _).comp t
        (((hasDerivAt_id t).const_mul σ).add (hasDerivAt_const t (lam * x)))).const_mul c
    rw [hd.deriv]; ring
  have hdx_fn : deriv (fun ξ ↦ c * Real.exp (σ * t + lam * ξ)) =
      fun ξ ↦ c * lam * Real.exp (σ * t + lam * ξ) :=
    funext fun ξ ↦ (hlin_x c t ξ).deriv
  have hdxx : deriv (deriv (fun ξ ↦ c * Real.exp (σ * t + lam * ξ))) x =
      c * lam ^ 2 * Real.exp (σ * t + lam * x) := by
    rw [hdx_fn, (hlin_x (c * lam) t x).deriv]; ring
  rw [hdt, congrFun hdx_fn x, hdxx]
  linear_combination -c * Real.exp (σ * t + lam * x) * hdisp

/-- Time-domain solution predicate for the interconnected open-loop viscous control system with
transport velocity $1 + \varepsilon$, viscosity $\eta$, boundary control input $U$, and measured
output $Y$. -/
def IsOpenLoopViscousSolution (η ε : ℝ) (y₁ y₂ : ℝ → ℝ → ℝ) (U Y : ℝ → ℝ) : Prop :=
  SatisfiesAdvectionDiffusionPDE η (1 + ε) y₁ ∧
    SatisfiesAdvectionDiffusionPDE η (1 + ε) y₂ ∧
    (∀ t : ℝ, y₁ t 0 = y₂ t 1 + U t) ∧
    (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
    (∀ t : ℝ, deriv (y₁ t) 1 = 0 ∧ deriv (y₂ t) 1 = 0) ∧
    ∀ t : ℝ, Y t = y₁ t 1

/-- Unfolding equation for `IsOpenLoopViscousSolution`. -/
theorem isOpenLoopViscousSolution_def (η ε : ℝ) (y₁ y₂ : ℝ → ℝ → ℝ) (U Y : ℝ → ℝ) :
    IsOpenLoopViscousSolution η ε y₁ y₂ U Y =
      (SatisfiesAdvectionDiffusionPDE η (1 + ε) y₁ ∧
        SatisfiesAdvectionDiffusionPDE η (1 + ε) y₂ ∧
        (∀ t : ℝ, y₁ t 0 = y₂ t 1 + U t) ∧
        (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
        (∀ t : ℝ, deriv (y₁ t) 1 = 0 ∧ deriv (y₂ t) 1 = 0) ∧
        ∀ t : ℝ, Y t = y₁ t 1) := by rfl

/-- Every spatially and temporally constant state $y_1 = y_2 = Y \equiv c$ with zero control
$U \equiv 0$ is an exact open-loop solution of `IsOpenLoopViscousSolution η ε`. -/
theorem isOpenLoopViscousSolution_const (η ε c : ℝ) :
    IsOpenLoopViscousSolution η ε (fun _ _ ↦ c) (fun _ _ ↦ c) (fun _ ↦ 0) (fun _ ↦ c) := by
  have hpde : SatisfiesAdvectionDiffusionPDE η (1 + ε) (fun _ _ ↦ c) := by
    simpa using satisfiesAdvectionDiffusionPDE_exp_mode η (1 + ε) c 0 0 (by ring)
  exact ⟨hpde, hpde, fun _ ↦ by ring, fun _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ rfl⟩

/-- Time-domain solution predicate for the closed-loop viscous control system under delayed
dead-beat output feedback $U(t) = -Y(t - 1) = -y_1(t - 1, 1)$. -/
def IsClosedLoopViscousSolution (η ε : ℝ) (y₁ y₂ : ℝ → ℝ → ℝ) : Prop :=
  IsOpenLoopViscousSolution η ε y₁ y₂ (fun t ↦ -y₁ (t - 1) 1) (fun t ↦ y₁ t 1)

/-- Unfolding equation for `IsClosedLoopViscousSolution`. -/
theorem isClosedLoopViscousSolution_def (η ε : ℝ) (y₁ y₂ : ℝ → ℝ → ℝ) :
    IsClosedLoopViscousSolution η ε y₁ y₂ =
      IsOpenLoopViscousSolution η ε y₁ y₂ (fun t ↦ -y₁ (t - 1) 1) (fun t ↦ y₁ t 1) := by rfl

/-- A constant state $(c, c)$ solves `IsClosedLoopViscousSolution η ε` if and only if $c = 0$,
showing that the delayed feedback removes nonzero steady-state modes. -/
@[simp]
theorem isClosedLoopViscousSolution_const_iff (η ε c : ℝ) :
    IsClosedLoopViscousSolution η ε (fun _ _ ↦ c) (fun _ _ ↦ c) ↔ c = 0 := by
  refine ⟨fun h ↦ by linarith [h.2.2.1 0], fun hc ↦ ?_⟩
  subst hc
  simpa [IsClosedLoopViscousSolution] using isOpenLoopViscousSolution_const η ε 0

/-! ### Frequency-domain viscous ODE boundary-value problem -/

/-- Frequency-domain boundary-value problem
$s y(x) + (1 + \varepsilon) y'(x) - \eta y''(x) = 0$ with Neumann right boundary condition
$y'(1) = 0$ and $C^2$ spatial regularity on $\mathbb{R}$. -/
def SatisfiesFreqViscousBVP (η ε : ℝ) (s : ℂ) (y : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 y ∧
    (∀ x : ℝ, s * y x + ((1 + ε : ℝ) : ℂ) * deriv y x - (η : ℂ) * deriv (deriv y) x = 0) ∧
    deriv y 1 = 0

/-- Unfolding equation for `SatisfiesFreqViscousBVP`. -/
theorem satisfiesFreqViscousBVP_def (η ε : ℝ) (s : ℂ) (y : ℝ → ℂ) :
    SatisfiesFreqViscousBVP η ε s y =
      (ContDiff ℝ 2 y ∧
        (∀ x : ℝ, s * y x + ((1 + ε : ℝ) : ℂ) * deriv y x - (η : ℂ) * deriv (deriv y) x = 0) ∧
        deriv y 1 = 0) := by rfl

private lemma eq_mul_exp_of_deriv_eq {lam : ℂ} {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hode : ∀ x : ℝ, deriv f x = lam * f x) (x₀ x : ℝ) :
    f x = f x₀ * Complex.exp (lam * ((x - x₀ : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun ξ ↦ Complex.exp (-lam * (ξ : ℂ)) * f ξ
  have hg_deriv : ∀ ξ : ℝ, HasDerivAt g 0 ξ := by
    intro ξ
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
        (-lam * Complex.exp (-lam * (ξ : ℂ))) ξ := by
      have h1 := (Complex.hasDerivAt_exp (-lam * (ξ : ℂ))).comp (ξ : ℂ)
        ((hasDerivAt_id (ξ : ℂ)).const_mul (-lam))
      simpa [mul_comm] using h1.comp_ofReal
    have hfξ : HasDerivAt f (lam * f ξ) ξ := by rw [← hode ξ]; exact (hf ξ).hasDerivAt
    convert hexp.mul hfξ using 1; ring
  have hg_const : g x = g x₀ :=
    is_const_of_deriv_eq_zero (fun ξ ↦ (hg_deriv ξ).differentiableAt)
      (fun ξ ↦ (hg_deriv ξ).deriv) x x₀
  dsimp only [g] at hg_const
  calc f x = Complex.exp (lam * (x : ℂ)) * (Complex.exp (-lam * (x : ℂ)) * f x) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp
    _ = f x₀ * (Complex.exp (lam * (x : ℂ)) * Complex.exp (-lam * (x₀ : ℂ))) := by
        rw [hg_const]; ring
    _ = f x₀ * Complex.exp (lam * ((x - x₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

private lemma eq_zero_of_satisfiesFreqViscousBVP_of_apply_one_eq_zero {η : ℝ} (hη : η ≠ 0)
    {ε : ℝ} {s : ℂ} {z : ℝ → ℂ} (hz : SatisfiesFreqViscousBVP η ε s z) (hz1 : z 1 = 0) :
    ∀ x : ℝ, z x = 0 := by
  rcases hz with ⟨hcd, hode, hdz1⟩
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hz_diff : Differentiable ℝ z := hcd.differentiable (by decide)
  have hdz_diff : Differentiable ℝ (deriv z) := hcd.differentiable_deriv_two
  set l1 := viscousLambda1 η ε s
  set l2 := viscousLambda2 η ε s
  let w : ℝ → ℂ := fun x ↦ deriv z x - l1 * z x
  have hw_diff : Differentiable ℝ w := hdz_diff.sub (hz_diff.const_mul l1)
  have hw_ode : ∀ x : ℝ, deriv w x = l2 * w x := by
    intro x
    have hw_deriv : HasDerivAt w (deriv (deriv z) x - l1 * deriv z x) x :=
      (hdz_diff x).hasDerivAt.sub (((hz_diff x).hasDerivAt).const_mul l1)
    rw [hw_deriv.deriv]
    have hv : ((1 + ε : ℝ) : ℂ) = (η : ℂ) * (l1 + l2) := by
      rw [viscousLambda1_add_viscousLambda2 hη ε s, mul_div_cancel₀ _ hηc]
    have hs : s = -(η : ℂ) * (l1 * l2) := by
      rw [viscousLambda1_mul_viscousLambda2 hη ε s, neg_mul, mul_div_cancel₀ _ hηc, neg_neg]
    have hode_x := hode x
    rw [hs, hv] at hode_x
    have hfactor :
        -(η : ℂ) * ((deriv (deriv z) x - l1 * deriv z x) - l2 * (deriv z x - l1 * z x)) = 0 := by
      linear_combination hode_x
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (neg_ne_zero.mpr hηc))
  have hw_zero : ∀ x : ℝ, w x = 0 := fun x ↦ by
    rw [eq_mul_exp_of_deriv_eq hw_diff hw_ode 1 x, show w 1 = 0 by simp [w, hdz1, hz1], zero_mul]
  intro x
  rw [eq_mul_exp_of_deriv_eq hz_diff (fun ξ ↦ sub_eq_zero.mp (hw_zero ξ)) 1 x, hz1, zero_mul]

/-- Normalized spatial basis solution $\varphi_{\eta,\varepsilon,s}(x)$ of
`SatisfiesFreqViscousBVP η ε s` satisfying $\varphi(1) = 1$ and $\varphi'(1) = 0$. -/
noncomputable def freqViscousBasisSol (η ε : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  let α : ℂ := ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))
  let μ : ℂ := cSqrt (viscousDisc η ε s) / (2 * (η : ℂ))
  let u : ℂ := ((1 - x : ℝ) : ℂ)
  Complex.exp (-α * u) * (Complex.cosh (μ * u) + α * u * sinhOverZ (μ * u))

/-- Explicit spatial solution $c \cdot \varphi_{\eta,\varepsilon,s}(x)$ of
`SatisfiesFreqViscousBVP η ε s` taking right boundary value $y(1) = c$. -/
noncomputable def freqViscousSol (η ε : ℝ) (s c : ℂ) (x : ℝ) : ℂ :=
  c * freqViscousBasisSol η ε s x

/-- Unfolding equation for `freqViscousBasisSol`. -/
theorem freqViscousBasisSol_def (η ε : ℝ) (s : ℂ) (x : ℝ) :
    freqViscousBasisSol η ε s x =
      let α : ℂ := ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))
      let μ : ℂ := cSqrt (viscousDisc η ε s) / (2 * (η : ℂ))
      let u : ℂ := ((1 - x : ℝ) : ℂ)
      Complex.exp (-α * u) * (Complex.cosh (μ * u) + α * u * sinhOverZ (μ * u)) := by rfl

/-- Unfolding equation for `freqViscousSol`. -/
theorem freqViscousSol_def (η ε : ℝ) (s c : ℂ) (x : ℝ) :
    freqViscousSol η ε s c x = c * freqViscousBasisSol η ε s x := by rfl

@[simp, grind =]
theorem freqViscousBasisSol_one (η ε : ℝ) (s : ℂ) :
    freqViscousBasisSol η ε s 1 = 1 := by simp [freqViscousBasisSol]

@[simp, grind =]
theorem freqViscousBasisSol_zero (η ε : ℝ) (s : ℂ) :
    freqViscousBasisSol η ε s 0 = viscousTransferDenom η ε s := by
  rw [freqViscousBasisSol_def, viscousTransferDenom_def]; simp

@[simp, grind =]
theorem freqViscousSol_one (η ε : ℝ) (s c : ℂ) :
    freqViscousSol η ε s c 1 = c := by simp [freqViscousSol]

@[simp, grind =]
theorem freqViscousSol_zero (η ε : ℝ) (s c : ℂ) :
    freqViscousSol η ε s c 0 = viscousTransferDenom η ε s * c := by
  rw [freqViscousSol, freqViscousBasisSol_zero, mul_comm]

private lemma exp_shift_contDiff (lam : ℂ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ Complex.exp (lam * ((x - 1 : ℝ) : ℂ))) := by
  have he : ContDiff ℂ 2 (fun z : ℂ ↦ Complex.exp (lam * (z - 1))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  convert (he.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff using 1
  ext x; simp

private lemma exp_shift_hasDerivAt (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Complex.exp (lam * ((ξ - 1 : ℝ) : ℂ)))
      (lam * Complex.exp (lam * ((x - 1 : ℝ) : ℂ))) x := by
  have hc := (Complex.hasDerivAt_exp (lam * ((x : ℂ) - 1))).comp (x : ℂ)
    (((hasDerivAt_id (x : ℂ)).sub (hasDerivAt_const (x : ℂ) 1)).const_mul lam)
  convert hc.comp_ofReal using 1
  · ext ξ; simp
  · push_cast; ring

private lemma satisfiesFreqViscousBVP_basis {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (s : ℂ) :
    SatisfiesFreqViscousBVP η ε s (freqViscousBasisSol η ε s) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  set α : ℂ := ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))
  set μ : ℂ := cSqrt (viscousDisc η ε s) / (2 * (η : ℂ))
  rcases eq_or_ne (viscousDisc η ε s) 0 with hdisc | hdisc
  · have hμ0 : μ = 0 := by simp [μ, hdisc]
    have hfn : freqViscousBasisSol η ε s =
        fun x : ℝ ↦ (1 - α * ((x - 1 : ℝ) : ℂ)) * Complex.exp (α * ((x - 1 : ℝ) : ℂ)) := by
      ext x
      rw [freqViscousBasisSol_def]
      change Complex.exp (-α * ((1 - x : ℝ) : ℂ)) *
          (Complex.cosh (μ * ((1 - x : ℝ) : ℂ)) +
            α * ((1 - x : ℝ) : ℂ) * sinhOverZ (μ * ((1 - x : ℝ) : ℂ))) = _
      rw [hμ0]
      simp only [zero_mul, Complex.cosh_zero, sinhOverZ_zero, mul_one]
      rw [show -α * ((1 - x : ℝ) : ℂ) = α * ((x - 1 : ℝ) : ℂ) by push_cast; ring,
        show 1 + α * ((1 - x : ℝ) : ℂ) = 1 - α * ((x - 1 : ℝ) : ℂ) by push_cast; ring, mul_comm]
    rw [hfn]
    have hpoly_cd : ContDiff ℝ 2 (fun x : ℝ ↦ (1 - α * ((x - 1 : ℝ) : ℂ))) := by
      have hc : ContDiff ℂ 2 (fun z : ℂ ↦ 1 - α * (z - 1)) :=
        contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
      convert (hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff using 1
      ext x; simp
    have hcd := hpoly_cd.mul (exp_shift_contDiff α)
    have hderiv1 : deriv
        (fun x : ℝ ↦ (1 - α * ((x - 1 : ℝ) : ℂ)) * Complex.exp (α * ((x - 1 : ℝ) : ℂ))) =
        fun x : ℝ ↦ -α ^ 2 * ((x - 1 : ℝ) : ℂ) * Complex.exp (α * ((x - 1 : ℝ) : ℂ)) := by
      ext x
      have hp : HasDerivAt (fun ξ : ℝ ↦ 1 - α * ((ξ - 1 : ℝ) : ℂ)) (-α) x := by
        have hc := (hasDerivAt_const (x : ℂ) 1).sub
          (((hasDerivAt_id (x : ℂ)).sub (hasDerivAt_const (x : ℂ) 1)).const_mul α)
        convert hc.comp_ofReal using 1 <;> [ext ξ; skip] <;> simp
      have hprod := hp.mul (exp_shift_hasDerivAt α x)
      change HasDerivAt (fun ξ : ℝ ↦
        (1 - α * ((ξ - 1 : ℝ) : ℂ)) * Complex.exp (α * ((ξ - 1 : ℝ) : ℂ))) _ x at hprod
      rw [hprod.deriv]; ring
    have hderiv2 : ∀ x : ℝ, deriv (deriv
        (fun ξ : ℝ ↦ (1 - α * ((ξ - 1 : ℝ) : ℂ)) * Complex.exp (α * ((ξ - 1 : ℝ) : ℂ)))) x =
        (-α ^ 2 - α ^ 3 * ((x - 1 : ℝ) : ℂ)) * Complex.exp (α * ((x - 1 : ℝ) : ℂ)) := by
      intro x; rw [hderiv1]
      have hp : HasDerivAt (fun ξ : ℝ ↦ -α ^ 2 * ((ξ - 1 : ℝ) : ℂ)) (-α ^ 2) x := by
        have hc := ((hasDerivAt_id (x : ℂ)).sub (hasDerivAt_const (x : ℂ) 1)).const_mul (-α ^ 2)
        convert hc.comp_ofReal using 1 <;> [ext ξ; skip] <;> simp
      have hprod := hp.mul (exp_shift_hasDerivAt α x)
      change HasDerivAt (fun ξ : ℝ ↦
        -α ^ 2 * ((ξ - 1 : ℝ) : ℂ) * Complex.exp (α * ((ξ - 1 : ℝ) : ℂ))) _ x at hprod
      rw [hprod.deriv]; ring
    refine ⟨hcd, fun x ↦ ?_, by rw [congrFun hderiv1 1]; simp⟩
    rw [hderiv2 x, congrFun hderiv1 x]
    have hv : ((1 + ε : ℝ) : ℂ) = 2 * (η : ℂ) * α := by simp only [α]; field_simp [hηc]
    have hs : s = -(η : ℂ) * α ^ 2 := by
      have hd := hdisc; rw [viscousDisc_def, hv] at hd
      have hd' : 4 * (η : ℂ) * ((η : ℂ) * α ^ 2 + s) = 0 := by linear_combination hd
      linear_combination (mul_eq_zero.mp hd').resolve_left (mul_ne_zero (by norm_num) hηc)
    rw [hs, hv]; ring
  · set l1 := viscousLambda1 η ε s
    set l2 := viscousLambda2 η ε s
    have hμ : μ ≠ 0 := div_ne_zero (cSqrt_ne_zero hdisc) (mul_ne_zero two_ne_zero hηc)
    have hl_ne : l1 - l2 ≠ 0 :=
      sub_ne_zero.mpr ((viscousLambda1_ne_viscousLambda2_iff hη).mpr hdisc)
    have hfn : freqViscousBasisSol η ε s = fun x : ℝ ↦
        (l1 / (l1 - l2)) * Complex.exp (l2 * ((x - 1 : ℝ) : ℂ)) -
          (l2 / (l1 - l2)) * Complex.exp (l1 * ((x - 1 : ℝ) : ℂ)) := by
      ext x; rw [freqViscousBasisSol_def]
      change Complex.exp (-α * ((1 - x : ℝ) : ℂ)) *
          (Complex.cosh (μ * ((1 - x : ℝ) : ℂ)) +
            α * ((1 - x : ℝ) : ℂ) * sinhOverZ (μ * ((1 - x : ℝ) : ℂ))) = _
      set u : ℂ := ((1 - x : ℝ) : ℂ)
      have husinh : u * sinhOverZ (μ * u) = Complex.sinh (μ * u) / μ := by
        rw [eq_div_iff hμ, show u * sinhOverZ (μ * u) * μ = (μ * u) * sinhOverZ (μ * u) by ring,
          mul_sinhOverZ]
      have hl1 : l1 = α + μ := by simp only [l1, viscousLambda1_def, α, μ, add_div]
      have hl2 : l2 = α - μ := by simp only [l2, viscousLambda2_def, α, μ, sub_div]
      have hexp1 : Complex.exp (l1 * ((x - 1 : ℝ) : ℂ)) =
          Complex.exp (-α * u) * Complex.exp (-μ * u) := by
        rw [← Complex.exp_add, hl1]; congr 1; simp only [u]; push_cast; ring
      have hexp2 : Complex.exp (l2 * ((x - 1 : ℝ) : ℂ)) =
          Complex.exp (-α * u) * Complex.exp (μ * u) := by
        rw [← Complex.exp_add, hl2]; congr 1; simp only [u]; push_cast; ring
      rw [mul_assoc α u _, husinh, hexp1, hexp2, hl1, hl2, Complex.cosh, Complex.sinh]
      field_simp [hμ]; ring
    rw [hfn]
    set c1 : ℂ := l1 / (l1 - l2)
    set c2 : ℂ := l2 / (l1 - l2)
    have hcd : ContDiff ℝ 2 (fun x : ℝ ↦
        c1 * Complex.exp (l2 * ((x - 1 : ℝ) : ℂ)) -
          c2 * Complex.exp (l1 * ((x - 1 : ℝ) : ℂ))) :=
      (contDiff_const.mul (exp_shift_contDiff l2)).sub
        (contDiff_const.mul (exp_shift_contDiff l1))
    have hd1 : deriv (fun x : ℝ ↦
        c1 * Complex.exp (l2 * ((x - 1 : ℝ) : ℂ)) -
          c2 * Complex.exp (l1 * ((x - 1 : ℝ) : ℂ))) = fun x : ℝ ↦
        c1 * l2 * Complex.exp (l2 * ((x - 1 : ℝ) : ℂ)) -
          c2 * l1 * Complex.exp (l1 * ((x - 1 : ℝ) : ℂ)) := by
      ext x
      have h := ((exp_shift_hasDerivAt l2 x).const_mul c1).sub
        ((exp_shift_hasDerivAt l1 x).const_mul c2)
      change HasDerivAt (fun ξ : ℝ ↦ c1 * Complex.exp (l2 * ((ξ - 1 : ℝ) : ℂ)) -
        c2 * Complex.exp (l1 * ((ξ - 1 : ℝ) : ℂ))) _ x at h
      rw [h.deriv]; ring
    have hd2 : ∀ x : ℝ, deriv (deriv (fun ξ : ℝ ↦
        c1 * Complex.exp (l2 * ((ξ - 1 : ℝ) : ℂ)) -
          c2 * Complex.exp (l1 * ((ξ - 1 : ℝ) : ℂ)))) x =
        c1 * l2 ^ 2 * Complex.exp (l2 * ((x - 1 : ℝ) : ℂ)) -
          c2 * l1 ^ 2 * Complex.exp (l1 * ((x - 1 : ℝ) : ℂ)) := by
      intro x; rw [hd1]
      have h := ((exp_shift_hasDerivAt l2 x).const_mul (c1 * l2)).sub
        ((exp_shift_hasDerivAt l1 x).const_mul (c2 * l1))
      change HasDerivAt (fun ξ : ℝ ↦ c1 * l2 * Complex.exp (l2 * ((ξ - 1 : ℝ) : ℂ)) -
        c2 * l1 * Complex.exp (l1 * ((ξ - 1 : ℝ) : ℂ))) _ x at h
      rw [h.deriv]; ring
    refine ⟨hcd, fun x ↦ ?_, ?_⟩
    · rw [hd2 x, congrFun hd1 x]
      linear_combination
        c2 * Complex.exp (l1 * ((x - 1 : ℝ) : ℂ)) * viscousLambda1_char_eq hη ε s -
          c1 * Complex.exp (l2 * ((x - 1 : ℝ) : ℂ)) * viscousLambda2_char_eq hη ε s
    · rw [congrFun hd1 1]
      simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, c1, c2]
      field_simp [hl_ne]; ring

/-- For every $\eta > 0$ and $c \in \mathbb{C}$, `freqViscousSol η ε s c` is a $C^2$ solution of
`SatisfiesFreqViscousBVP η ε s` satisfying `y 1 = c` and
`y 0 = viscousTransferDenom η ε s * c`. -/
theorem satisfiesFreqViscousBVP_freqViscousSol {η : ℝ} (hη : 0 < η) (ε : ℝ) (s c : ℂ) :
    SatisfiesFreqViscousBVP η ε s (freqViscousSol η ε s c) := by
  obtain ⟨hcd, hode, hd1⟩ := satisfiesFreqViscousBVP_basis hη.ne' ε s
  have hdiff : Differentiable ℝ (freqViscousBasisSol η ε s) := hcd.differentiable (by decide)
  have hd_diff : Differentiable ℝ (deriv (freqViscousBasisSol η ε s)) :=
    hcd.differentiable_deriv_two
  have hderiv1 : deriv (freqViscousSol η ε s c) =
      fun x ↦ c * deriv (freqViscousBasisSol η ε s) x :=
    funext fun x ↦ (((hdiff x).hasDerivAt).const_mul c).deriv
  have hderiv2 : ∀ x : ℝ, deriv (deriv (freqViscousSol η ε s c)) x =
      c * deriv (deriv (freqViscousBasisSol η ε s)) x := fun x ↦ by
    rw [hderiv1]; exact (((hd_diff x).hasDerivAt).const_mul c).deriv
  refine ⟨contDiff_const.mul hcd, fun x ↦ ?_, by rw [congrFun hderiv1 1, hd1, mul_zero]⟩
  rw [congrFun hderiv1 x, hderiv2 x, freqViscousSol_def]
  linear_combination c * hode x

/-- Uniqueness and explicit representation for `SatisfiesFreqViscousBVP`: for $\eta > 0$, every
solution $y$ equals `freqViscousSol η ε s (y 1)` everywhere on $\mathbb{R}$. -/
theorem SatisfiesFreqViscousBVP.eq_freqViscousSol {η : ℝ} (hη : 0 < η) {ε : ℝ} {s : ℂ}
    {y : ℝ → ℂ} (hy : SatisfiesFreqViscousBVP η ε s y) (x : ℝ) :
    y x = freqViscousSol η ε s (y 1) x := by
  let g : ℝ → ℂ := freqViscousSol η ε s (y 1)
  have hg : SatisfiesFreqViscousBVP η ε s g := satisfiesFreqViscousBVP_freqViscousSol hη ε s (y 1)
  let z : ℝ → ℂ := fun ξ ↦ y ξ - g ξ
  have hy_diff : Differentiable ℝ y := hy.1.differentiable (by decide)
  have hg_diff : Differentiable ℝ g := hg.1.differentiable (by decide)
  have hdy_diff : Differentiable ℝ (deriv y) := hy.1.differentiable_deriv_two
  have hdg_diff : Differentiable ℝ (deriv g) := hg.1.differentiable_deriv_two
  have hdz : deriv z = fun ξ ↦ deriv y ξ - deriv g ξ :=
    funext fun ξ ↦ (((hy_diff ξ).hasDerivAt).sub ((hg_diff ξ).hasDerivAt)).deriv
  have hd2z : ∀ ξ : ℝ, deriv (deriv z) ξ = deriv (deriv y) ξ - deriv (deriv g) ξ := fun ξ ↦ by
    rw [hdz]; exact (((hdy_diff ξ).hasDerivAt).sub ((hdg_diff ξ).hasDerivAt)).deriv
  have hz_bvp : SatisfiesFreqViscousBVP η ε s z := by
    refine ⟨hy.1.sub hg.1, fun ξ ↦ ?_, by rw [congrFun hdz 1, hy.2.2, hg.2.2, sub_self]⟩
    rw [congrFun hdz ξ, hd2z ξ]; simp only [z]
    linear_combination hy.2.1 ξ - hg.2.1 ξ
  exact sub_eq_zero.mp
    (eq_zero_of_satisfiesFreqViscousBVP_of_apply_one_eq_zero hη.ne' hz_bvp (by simp [z, g]) x)

/-- Exact boundary-transfer identity for `SatisfiesFreqViscousBVP`: for $\eta > 0$, every solution
$y$ satisfies $y(0) = \mathrm{viscousTransferDenom}(\eta, \varepsilon, s) \cdot y(1)$ whether the
characteristic roots are distinct or repeated. -/
theorem SatisfiesFreqViscousBVP.apply_zero_eq {η : ℝ} (hη : 0 < η) {ε : ℝ} {s : ℂ}
    {y : ℝ → ℂ} (hy : SatisfiesFreqViscousBVP η ε s y) :
    y 0 = viscousTransferDenom η ε s * y 1 := by
  rw [hy.eq_freqViscousSol hη 0, freqViscousSol_zero]

/-- When $\eta > 0$ and `viscousTransferDenom η ε s ≠ 0`, every solution $y$ of
`SatisfiesFreqViscousBVP η ε s` satisfies $y(1) = f_{\eta,\varepsilon}(s) \cdot y(0)$. -/
theorem SatisfiesFreqViscousBVP.apply_one_eq_viscousTransfer_mul {η : ℝ} (hη : 0 < η)
    {ε : ℝ} {s : ℂ} {y : ℝ → ℂ} (hy : SatisfiesFreqViscousBVP η ε s y)
    (hdenom : viscousTransferDenom η ε s ≠ 0) :
    y 1 = viscousTransfer η ε s * y 0 := by
  rw [hy.apply_zero_eq hη, viscousTransfer_def, inv_mul_cancel_left₀ hdenom]

/-! ### Closed-loop spectrum, double-root counterexample, and frequency-domain BVP equivalence -/

/-- Closed-loop characteristic spectrum
$\mathcal{S}_{\eta,\varepsilon} = \{s \in \mathbb{C} \mid f_{\eta,\varepsilon}(s)^2 -
f_{\eta,\varepsilon}(s) e^{-s} - 1 = 0\}$ under delayed dead-beat output feedback
$U(t) = -Y(t - 1)$. -/
def viscousClosedLoopSpectrum (η ε : ℝ) : Set ℂ :=
  {s : ℂ | viscousTransfer η ε s ^ 2 - viscousTransfer η ε s * Complex.exp (-s) - 1 = 0}

/-- Maximal spectral abscissa
$\sigma_{\eta,\varepsilon} = \sup \{\mathrm{Re}(s) \mid s \in \mathcal{S}_{\eta,\varepsilon}\}$. -/
noncomputable def viscousMaxAbscissa (η ε : ℝ) : ℝ :=
  sSup (Complex.re '' viscousClosedLoopSpectrum η ε)

/-- Unperturbed closed-loop spectrum $\mathcal{S}_\eta = \mathcal{S}_{\eta,0}$ at nominal unit
transport velocity. -/
def unperturbedSpectrum (η : ℝ) : Set ℂ := viscousClosedLoopSpectrum η 0

/-- Unperturbed maximal spectral abscissa $\sigma_\eta = \sigma_{\eta,0}$ at nominal unit transport
velocity. -/
noncomputable def unperturbedMaxAbscissa (η : ℝ) : ℝ := viscousMaxAbscissa η 0

/-- Unfolding equation for `viscousClosedLoopSpectrum`. -/
theorem viscousClosedLoopSpectrum_def (η ε : ℝ) :
    viscousClosedLoopSpectrum η ε =
      {s : ℂ | viscousTransfer η ε s ^ 2 - viscousTransfer η ε s * Complex.exp (-s) - 1 = 0} := by
  rfl

@[simp, grind =]
theorem mem_viscousClosedLoopSpectrum_iff {η ε : ℝ} {s : ℂ} :
    s ∈ viscousClosedLoopSpectrum η ε ↔
      viscousTransfer η ε s ^ 2 - viscousTransfer η ε s * Complex.exp (-s) - 1 = 0 := by rfl

/-- Unfolding equation for `viscousMaxAbscissa`. -/
theorem viscousMaxAbscissa_def (η ε : ℝ) :
    viscousMaxAbscissa η ε = sSup (Complex.re '' viscousClosedLoopSpectrum η ε) := by rfl

/-- Unfolding equation for `unperturbedSpectrum`. -/
theorem unperturbedSpectrum_def (η : ℝ) :
    unperturbedSpectrum η = viscousClosedLoopSpectrum η 0 := by rfl

/-- Specialization identity $\mathcal{S}_{\eta,0} = \mathcal{S}_\eta$. -/
theorem viscousClosedLoopSpectrum_zero (η : ℝ) :
    viscousClosedLoopSpectrum η 0 = unperturbedSpectrum η := by rfl

@[simp, grind =]
theorem mem_unperturbedSpectrum_iff {η : ℝ} {s : ℂ} :
    s ∈ unperturbedSpectrum η ↔
      unperturbedTransfer η s ^ 2 - unperturbedTransfer η s * Complex.exp (-s) - 1 = 0 := by
  simp [unperturbedSpectrum, unperturbedTransfer_def]

/-- Unfolding equation for `unperturbedMaxAbscissa`. -/
theorem unperturbedMaxAbscissa_def (η : ℝ) :
    unperturbedMaxAbscissa η = viscousMaxAbscissa η 0 := by rfl

/-- Specialization identity $\sigma_{\eta,0} = \sigma_\eta$. -/
theorem viscousMaxAbscissa_zero (η : ℝ) :
    viscousMaxAbscissa η 0 = unperturbedMaxAbscissa η := by rfl

/-- Explicit supremum characterization of `unperturbedMaxAbscissa`. -/
theorem unperturbedMaxAbscissa_eq_sSup (η : ℝ) :
    unperturbedMaxAbscissa η = sSup (Complex.re '' unperturbedSpectrum η) := by rfl

/-- Denominator-cleared characterization of `viscousClosedLoopSpectrum`: for all
$\eta, \varepsilon \in \mathbb{R}$ and $s \in \mathbb{C}$, $s \in \mathcal{S}_{\eta,\varepsilon}$
if and only if $1 - D_{\eta,\varepsilon}(s) e^{-s} - D_{\eta,\varepsilon}(s)^2 = 0$, where
$D_{\eta,\varepsilon}(s) = \mathrm{viscousTransferDenom}(\eta, \varepsilon, s)$. -/
theorem viscousClosedLoopSpectrum_iff_denom (η ε : ℝ) (s : ℂ) :
    s ∈ viscousClosedLoopSpectrum η ε ↔
      1 - viscousTransferDenom η ε s * Complex.exp (-s) - viscousTransferDenom η ε s ^ 2 = 0 := by
  rw [mem_viscousClosedLoopSpectrum_iff, viscousTransfer_def]
  set D := viscousTransferDenom η ε s
  rcases eq_or_ne D 0 with hD | hD
  · simp [hD]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congrArg (fun z ↦ D ^ 2 * z) h
      simp only [mul_zero] at hmul
      calc 1 - D * Complex.exp (-s) - D ^ 2
          = D ^ 2 * ((D⁻¹) ^ 2 - D⁻¹ * Complex.exp (-s) - 1) := by field_simp [hD]
        _ = 0 := hmul
    · apply mul_left_cancel₀ (pow_ne_zero 2 hD)
      rw [mul_zero]
      calc D ^ 2 * ((D⁻¹) ^ 2 - D⁻¹ * Complex.exp (-s) - 1)
          = 1 - D * Complex.exp (-s) - D ^ 2 := by field_simp [hD]
        _ = 0 := h

/-- Denominator-cleared characterization of `unperturbedSpectrum`. -/
theorem unperturbedSpectrum_iff_denom (η : ℝ) (s : ℂ) :
    s ∈ unperturbedSpectrum η ↔
      1 - viscousTransferDenom η 0 s * Complex.exp (-s) - viscousTransferDenom η 0 s ^ 2 = 0 :=
  viscousClosedLoopSpectrum_iff_denom η 0 s

/-- Exact double-root evaluation of `unperturbedTransfer` at $s = -1/(4\eta)$ for $\eta > 0$:
$f_\eta(-1/(4\eta)) = e^{1/(2\eta)} / (1 + 1/(2\eta))$. -/
theorem unperturbedTransfer_neg_inv_four_eta {η : ℝ} (hη : 0 < η) :
    unperturbedTransfer η (-1 / (4 * (η : ℂ))) =
      Complex.exp (1 / (2 * (η : ℂ))) / (1 + 1 / (2 * (η : ℂ))) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hdisc : viscousDisc η 0 (-1 / (4 * (η : ℂ))) = 0 := by
    rw [viscousDisc_zero_eps]; field_simp [hηc]; ring
  rw [unperturbedTransfer_def, viscousTransfer_def,
    viscousTransferDenom_of_viscousDisc_eq_zero hdisc,
    show ((1 + (0 : ℝ) : ℝ) : ℂ) = 1 by norm_num, mul_inv,
    show (-1 : ℂ) / (2 * (η : ℂ)) = -(1 / (2 * (η : ℂ))) by ring,
    Complex.exp_neg, inv_inv, ← div_eq_mul_inv]

/-- Concrete verification at $\eta = 1/2$ that the double-root point $s = -1/(4\eta) = -1/2$ does
not belong to `unperturbedSpectrum (1 / 2)` (confirming that $z = 0$ is an extraneous root of the
multiplied equation $X_\eta(z)^2 + z e^{-(z^2 - 1)/(4\eta)} X_\eta(z) - z^2 = 0$). -/
theorem neg_half_notMem_unperturbedSpectrum_half :
    (-1 / 2 : ℂ) ∉ unperturbedSpectrum (1 / 2) := by
  rw [unperturbedSpectrum_iff_denom]
  have hdisc : viscousDisc (1 / 2) 0 (-1 / 2 : ℂ) = 0 := by rw [viscousDisc_zero_eps]; norm_num
  rw [viscousTransferDenom_of_viscousDisc_eq_zero hdisc]
  intro h
  rw [show -((1 + (0 : ℝ) : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num,
    show 1 + ((1 + (0 : ℝ) : ℝ) : ℂ) / (2 * ((1 / 2 : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) by norm_num,
    show -(-1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp] at h
  have hcast :
      (1 : ℂ) - ((Real.exp (-1) : ℝ) : ℂ) * ((2 : ℝ) : ℂ) * ((Real.exp (1 / 2) : ℝ) : ℂ) -
        (((Real.exp (-1) : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) ^ 2 =
        ((1 - 2 * Real.exp (-1) * Real.exp (1 / 2) - 4 * Real.exp (-1) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast] at h
  have hreal := Complex.ofReal_eq_zero.mp h
  have hexp_prod : Real.exp (-1) * Real.exp (1 / 2) = Real.exp (-1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hreal' : 1 - 2 * Real.exp (-1 / 2) - 4 * Real.exp (-1) ^ 2 = 0 := by
    linear_combination hreal + 2 * hexp_prod
  linarith [Real.add_one_le_exp (-1 / 2 : ℝ), sq_pos_of_pos (Real.exp_pos (-1))]

/-- Frequency-domain closed-loop boundary-value system for the two viscous plant states $y_1, y_2$
and the unit-delay controller transport state $\hat{y}_2$ on $\mathbb{R}$. -/
def IsClosedLoopFreqSolution (η ε : ℝ) (s : ℂ) (y₁ y₂ yHat₂ : ℝ → ℂ) : Prop :=
  SatisfiesFreqViscousBVP η ε s y₁ ∧
    SatisfiesFreqViscousBVP η ε s y₂ ∧
    ContDiff ℝ 1 yHat₂ ∧
    (∀ x : ℝ, s * yHat₂ x + deriv yHat₂ x = 0) ∧
    y₁ 0 = y₂ 1 - yHat₂ 1 ∧
    y₂ 0 = y₁ 1 ∧
    yHat₂ 0 = y₁ 1

/-- Unfolding equation for `IsClosedLoopFreqSolution`. -/
theorem isClosedLoopFreqSolution_def (η ε : ℝ) (s : ℂ) (y₁ y₂ yHat₂ : ℝ → ℂ) :
    IsClosedLoopFreqSolution η ε s y₁ y₂ yHat₂ =
      (SatisfiesFreqViscousBVP η ε s y₁ ∧
        SatisfiesFreqViscousBVP η ε s y₂ ∧
        ContDiff ℝ 1 yHat₂ ∧
        (∀ x : ℝ, s * yHat₂ x + deriv yHat₂ x = 0) ∧
        y₁ 0 = y₂ 1 - yHat₂ 1 ∧
        y₂ 0 = y₁ 1 ∧
        yHat₂ 0 = y₁ 1) := by rfl

/-- Every solution of `IsClosedLoopFreqSolution η ε s` satisfies the pure-delay transfer relation
$\hat{y}_2(x) = \hat{y}_2(0) e^{-s x}$ for all $x \in \mathbb{R}$. -/
theorem IsClosedLoopFreqSolution.yHat₂_eq {η ε : ℝ} {s : ℂ} {y₁ y₂ yHat₂ : ℝ → ℂ}
    (hsol : IsClosedLoopFreqSolution η ε s y₁ y₂ yHat₂) (x : ℝ) :
    yHat₂ x = yHat₂ 0 * Complex.exp (-s * (x : ℂ)) := by
  have hdiff : Differentiable ℝ yHat₂ := hsol.2.2.1.differentiable one_ne_zero
  have hode : ∀ ξ : ℝ, deriv yHat₂ ξ = -s * yHat₂ ξ := fun ξ ↦ by
    linear_combination hsol.2.2.2.1 ξ
  simpa using eq_mul_exp_of_deriv_eq hdiff hode 0 x

/-- Every solution of `IsClosedLoopFreqSolution η ε s` satisfies the boundary delay relation
$\hat{y}_2(1) = e^{-s} \hat{y}_2(0)$. -/
theorem IsClosedLoopFreqSolution.yHat₂_apply_one {η ε : ℝ} {s : ℂ} {y₁ y₂ yHat₂ : ℝ → ℂ}
    (hsol : IsClosedLoopFreqSolution η ε s y₁ y₂ yHat₂) :
    yHat₂ 1 = Complex.exp (-s) * yHat₂ 0 := by
  rw [hsol.yHat₂_eq 1]; simp [mul_comm]

/-- For $\eta > 0$, a complex frequency $s$ lies in `viscousClosedLoopSpectrum η ε` if and only if
the closed-loop frequency-domain boundary-value system `IsClosedLoopFreqSolution η ε s` admits a
nonzero solution $(y_1, y_2, \hat{y}_2)$. -/
theorem mem_viscousClosedLoopSpectrum_iff_exists_closedLoopFreqSolution {η : ℝ} (hη : 0 < η)
    (ε : ℝ) (s : ℂ) :
    s ∈ viscousClosedLoopSpectrum η ε ↔
      ∃ y₁ y₂ yHat₂ : ℝ → ℂ,
        IsClosedLoopFreqSolution η ε s y₁ y₂ yHat₂ ∧ (y₁ ≠ 0 ∨ y₂ ≠ 0 ∨ yHat₂ ≠ 0) := by
  rw [viscousClosedLoopSpectrum_iff_denom]
  set D := viscousTransferDenom η ε s
  refine ⟨fun hchar ↦ ?_, ?_⟩
  · refine ⟨freqViscousSol η ε s D, freqViscousSol η ε s 1,
      fun x : ℝ ↦ D * Complex.exp (-s * (x : ℂ)), ?_, ?_⟩
    · have hyHat_cd : ContDiff ℝ 1 (fun x : ℝ ↦ D * Complex.exp (-s * (x : ℂ))) := by
        have hc : ContDiff ℂ 1 (fun z : ℂ ↦ D * Complex.exp (-s * z)) :=
          contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        convert (hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff using 1
        ext x; simp
      have hyHat_ode : ∀ x : ℝ, s * (D * Complex.exp (-s * (x : ℂ))) +
          deriv (fun ξ : ℝ ↦ D * Complex.exp (-s * (ξ : ℂ))) x = 0 := by
        intro x
        have hc : HasDerivAt (fun z : ℂ ↦ D * Complex.exp (-s * z))
            (D * (Complex.exp (-s * (x : ℂ)) * (-s * 1))) (x : ℂ) :=
          ((Complex.hasDerivAt_exp (-s * (x : ℂ))).comp (x : ℂ)
            ((hasDerivAt_id (x : ℂ)).const_mul (-s))).const_mul D
        rw [hc.comp_ofReal.deriv]; ring
      refine ⟨satisfiesFreqViscousBVP_freqViscousSol hη ε s D,
        satisfiesFreqViscousBVP_freqViscousSol hη ε s 1, hyHat_cd, hyHat_ode, ?_, by simp [D],
        by simp⟩
      simp only [freqViscousSol_zero, freqViscousSol_one, Complex.ofReal_one, mul_one]
      linear_combination -hchar
    · exact Or.inr (Or.inl fun h0 ↦ by simpa using congrFun h0 1)
  · rintro ⟨y₁, y₂, yHat₂, hsol, hne⟩
    have hy1_zero : y₁ 0 = D * y₁ 1 := hsol.1.apply_zero_eq hη
    have hy2_zero : y₂ 0 = D * y₂ 1 := hsol.2.1.apply_zero_eq hη
    have hyHat1 : yHat₂ 1 = Complex.exp (-s) * yHat₂ 0 := hsol.yHat₂_apply_one
    have hbc1 : y₁ 0 = y₂ 1 - yHat₂ 1 := hsol.2.2.2.2.1
    have hbc2 : y₂ 0 = y₁ 1 := hsol.2.2.2.2.2.1
    have hbc3 : yHat₂ 0 = y₁ 1 := hsol.2.2.2.2.2.2
    have hc1 : y₁ 1 = D * y₂ 1 := by rw [← hbc2, hy2_zero]
    have hrel : (1 - D * Complex.exp (-s) - D ^ 2) * y₂ 1 = 0 := by
      have h1 : D * (D * y₂ 1) = y₂ 1 - Complex.exp (-s) * (D * y₂ 1) := by
        rw [← hc1, ← hy1_zero, hbc1, hyHat1, hbc3, hc1]
      linear_combination -h1
    have hy2_one_ne : y₂ 1 ≠ 0 := by
      intro hy2_0
      have hy1_0 : y₁ 1 = 0 := by rw [hc1, hy2_0, mul_zero]
      have hy1_fn : y₁ = 0 := funext fun x ↦ by
        rw [hsol.1.eq_freqViscousSol hη x, hy1_0, freqViscousSol_def, zero_mul, Pi.zero_apply]
      have hy2_fn : y₂ = 0 := funext fun x ↦ by
        rw [hsol.2.1.eq_freqViscousSol hη x, hy2_0, freqViscousSol_def, zero_mul, Pi.zero_apply]
      have hyHat_fn : yHat₂ = 0 := funext fun x ↦ by
        rw [hsol.yHat₂_eq x, hbc3, hy1_0, zero_mul, Pi.zero_apply]
      rcases hne with h | h | h <;> [exact h hy1_fn; exact h hy2_fn; exact h hyHat_fn]
    exact (mul_eq_zero.mp hrel).resolve_right hy2_one_ne

/-- Unperturbed closed-loop frequency-domain BVP characterization: for $\eta > 0$,
$s \in \mathcal{S}_\eta$ if and only if `IsClosedLoopFreqSolution η 0 s` admits a nonzero solution
$(y_1, y_2, \hat{y}_2)$. -/
theorem mem_unperturbedSpectrum_iff_exists_closedLoopFreqSolution {η : ℝ} (hη : 0 < η) (s : ℂ) :
    s ∈ unperturbedSpectrum η ↔
      ∃ y₁ y₂ yHat₂ : ℝ → ℂ,
        IsClosedLoopFreqSolution η 0 s y₁ y₂ yHat₂ ∧ (y₁ ≠ 0 ∨ y₂ ≠ 0 ∨ yHat₂ ≠ 0) :=
  mem_viscousClosedLoopSpectrum_iff_exists_closedLoopFreqSolution hη 0 s

/-- Direct ODE boundary-value witness that at $\eta = 1/2$, the double-root frequency $s = -1/2$
admits no nonzero solution $(y_1, y_2, \hat{y}_2)$ of `IsClosedLoopFreqSolution (1 / 2) 0 (-1 / 2)`.
-/
theorem not_exists_closedLoopFreqSolution_neg_half_half :
    ¬ ∃ y₁ y₂ yHat₂ : ℝ → ℂ,
      IsClosedLoopFreqSolution (1 / 2) 0 (-1 / 2 : ℂ) y₁ y₂ yHat₂ ∧
        (y₁ ≠ 0 ∨ y₂ ≠ 0 ∨ yHat₂ ≠ 0) := by
  rw [← mem_unperturbedSpectrum_iff_exists_closedLoopFreqSolution (by norm_num)]
  exact neg_half_notMem_unperturbedSpectrum_half

/-! ### High-frequency transfer decay and spectral-abscissa maximum attainment -/

/-- For fixed $\eta > 0$ and bounded velocity perturbations $|\varepsilon_n| \le E$, any sequence
$s_n \in \mathbb{C}$ in a right half-plane $\mathrm{Re}(s_n) \ge B$ with $\|s_n\| \to +\infty$
satisfies $\mathrm{Re}\sqrt{(1 + \varepsilon_n)^2 + 4\eta s_n} \to +\infty$. -/
theorem tendsto_cSqrt_viscousDisc_re_atTop {η B : ℝ} (hη : 0 < η) {ε : ℕ → ℝ}
    (hε : ∃ E : ℝ, ∀ n, |ε n| ≤ E) {s : ℕ → ℂ} (hre : ∀ n, B ≤ (s n).re)
    (hs : Filter.Tendsto (fun n ↦ ‖s n‖) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (cSqrt (viscousDisc η (ε n) (s n))).re)
      Filter.atTop Filter.atTop := by
  obtain ⟨E, hE⟩ := hε
  have hE_nonneg : 0 ≤ E := (abs_nonneg (ε 0)).trans (hE 0)
  rw [Filter.tendsto_atTop]
  intro M
  set M' : ℝ := max M 0
  have h4η : 0 < 4 * η := by positivity
  filter_upwards [Filter.tendsto_atTop.mp hs
    ((2 * M' ^ 2 + (1 + E) ^ 2 - 4 * η * B) / (4 * η))] with n hn
  set w : ℂ := viscousDisc η (ε n) (s n)
  have hv_le : (1 + ε n) ^ 2 ≤ (1 + E) ^ 2 := by
    have habs : |1 + ε n| ≤ 1 + E :=
      (abs_add_le 1 (ε n)).trans (by simp only [abs_one]; linarith [hE n])
    have hsq : |1 + ε n| ^ 2 ≤ (1 + E) ^ 2 := by nlinarith [abs_nonneg (1 + ε n)]
    rwa [sq_abs] at hsq
  have hw_re : 4 * η * B ≤ w.re := by
    have hre_eq : w.re = (1 + ε n) ^ 2 + 4 * η * (s n).re := by
      simp only [w, viscousDisc_def]; norm_cast; simp [sq, Complex.add_re, Complex.mul_re]
    nlinarith [sq_nonneg (1 + ε n), hre n]
  have hw_norm : 4 * η * ‖s n‖ - (1 + E) ^ 2 ≤ ‖w‖ := by
    have htri : ‖(4 * (η : ℂ)) * s n‖ ≤ ‖w‖ + ‖((1 + ε n : ℝ) : ℂ) ^ 2‖ := by
      rw [show (4 * (η : ℂ)) * s n = w - ((1 + ε n : ℝ) : ℂ) ^ 2 by
        simp only [w, viscousDisc_def]; ring]
      exact norm_sub_le _ _
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hη.le,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
    linarith
  have h4ηs : 2 * M' ^ 2 + (1 + E) ^ 2 - 4 * η * B ≤ 4 * η * ‖s n‖ := by
    linarith [(div_le_iff₀ h4η).mp hn]
  have hsq_ge : M' ^ 2 ≤ (cSqrt w).re ^ 2 := by linarith [two_mul_sq_cSqrt_re w]
  have hre_ge : M' ≤ (cSqrt w).re := by nlinarith [le_max_right M 0, cSqrt_re_nonneg w]
  exact (le_max_left M 0).trans hre_ge

/-- High-frequency norm growth of `viscousTransferDenom`: for fixed $\eta > 0$, bounded
$|\varepsilon_n| \le E$, and $\mathrm{Re}(s_n) \ge B$ with $\|s_n\| \to +\infty$, we have
$\|\mathrm{viscousTransferDenom}(\eta, \varepsilon_n, s_n)\| \to +\infty$. -/
theorem tendsto_norm_viscousTransferDenom_atTop {η B : ℝ} (hη : 0 < η) {ε : ℕ → ℝ}
    (hε : ∃ E : ℝ, ∀ n, |ε n| ≤ E) {s : ℕ → ℂ} (hre : ∀ n, B ≤ (s n).re)
    (hs : Filter.Tendsto (fun n ↦ ‖s n‖) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ ‖viscousTransferDenom η (ε n) (s n)‖)
      Filter.atTop Filter.atTop := by
  have hz_re := tendsto_cSqrt_viscousDisc_re_atTop hη hε hre hs
  obtain ⟨E, hE⟩ := hε
  have hE_nonneg : 0 ≤ E := (abs_nonneg (ε 0)).trans (hE 0)
  have hexp_atTop : Filter.Tendsto
      (fun n ↦ (1 / 4 : ℝ) *
        Real.exp (((cSqrt (viscousDisc η (ε n) (s n))).re - (1 + E)) / (2 * η)) - 3 / 4)
      Filter.atTop Filter.atTop := by
    have hlin := (Filter.tendsto_atTop_add_const_right _ (-(1 + E)) hz_re).atTop_div_const
      (by positivity : 0 < 2 * η)
    exact (Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp hlin)
      ).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hexp_atTop
  filter_upwards [Filter.tendsto_atTop.mp hz_re (2 * (1 + E) + 2)] with n hn
  set z : ℂ := cSqrt (viscousDisc η (ε n) (s n))
  set v : ℂ := ((1 + ε n : ℝ) : ℂ)
  have hz_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos
  have hv_norm : ‖v‖ ≤ 1 + E := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_add_le 1 (ε n)).trans (by simp only [abs_one]; linarith [hE n])
  have hquot_le : ‖v / z‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hz_pos (Complex.re_le_norm z))]
    linarith [Complex.re_le_norm z]
  have hc1_ge : 1 / 4 ≤ ‖(v + z) / (2 * z)‖ := by
    rw [show (v + z) / (2 * z) = (1 + v / z) / 2 by field_simp [hz_ne]; ring,
      norm_div, Complex.norm_ofNat]
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + v / z‖ + ‖v / z‖ := by
      simpa using norm_sub_le ((1 : ℂ) + v / z) (v / z)
    linarith
  have hc2_le : ‖(v - z) / (2 * z)‖ ≤ 3 / 4 := by
    rw [show (v - z) / (2 * z) = (v / z - 1) / 2 by field_simp [hz_ne],
      norm_div, Complex.norm_ofNat]
    have htri : ‖v / z - 1‖ ≤ ‖v / z‖ + 1 := by simpa using norm_sub_le (v / z) (1 : ℂ)
    linarith
  have h2η : (2 * (η : ℂ)) = ((2 * η : ℝ) : ℂ) := by push_cast; ring
  have hexp2_ge : Real.exp ((z.re - (1 + E)) / (2 * η)) ≤
      ‖Complex.exp (-viscousLambda2 η (ε n) (s n))‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [viscousLambda2_def, h2η, ← neg_div, Complex.div_ofReal_re, Complex.neg_re,
      Complex.sub_re, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hE n)).2]) (by positivity)
  have hexp1_le : ‖Complex.exp (-viscousLambda1 η (ε n) (s n))‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]; apply Real.exp_le_exp.mpr
    rw [viscousLambda1_def, h2η, ← neg_div, Complex.div_ofReal_re, Complex.neg_re,
      Complex.add_re, Complex.ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (hE n)).1]) (by positivity)
  set A : ℂ := (v + z) / (2 * z) * Complex.exp (-viscousLambda2 η (ε n) (s n))
  set B_term : ℂ := (v - z) / (2 * z) * Complex.exp (-viscousLambda1 η (ε n) (s n))
  have hD_eq : viscousTransferDenom η (ε n) (s n) = A - B_term := by
    have hid : z * viscousTransferDenom η (ε n) (s n) =
        (v + z) / 2 * Complex.exp (-viscousLambda2 η (ε n) (s n)) -
          (v - z) / 2 * Complex.exp (-viscousLambda1 η (ε n) (s n)) :=
      cSqrt_mul_viscousTransferDenom hη.ne' (ε n) (s n)
    apply mul_left_cancel₀ hz_ne
    rw [hid]; simp only [A, B_term]; field_simp [hz_ne]
  have htri_D : ‖A‖ ≤ ‖viscousTransferDenom η (ε n) (s n)‖ + ‖B_term‖ := by
    rw [hD_eq]; simpa only [sub_add_cancel] using norm_add_le (A - B_term) B_term
  have h1 : 1 / 4 * Real.exp ((z.re - (1 + E)) / (2 * η)) ≤ ‖A‖ := by
    simpa only [A, norm_mul] using mul_le_mul hc1_ge hexp2_ge (Real.exp_nonneg _) (by positivity)
  have h2 : ‖B_term‖ ≤ 3 / 4 := by
    simpa only [B_term, norm_mul, mul_one] using
      mul_le_mul hc2_le hexp1_le (norm_nonneg _) (by norm_num)
  linarith

/-- High-frequency decay of `viscousTransfer`: for fixed $\eta > 0$, bounded
$|\varepsilon_n| \le E$, and $\mathrm{Re}(s_n) \ge B$ with $\|s_n\| \to +\infty$, we have
$f_{\eta,\varepsilon_n}(s_n) \to 0$. -/
theorem tendsto_viscousTransfer_nhds_zero_of_norm_atTop {η B : ℝ} (hη : 0 < η) {ε : ℕ → ℝ}
    (hε : ∃ E : ℝ, ∀ n, |ε n| ≤ E) {s : ℕ → ℂ} (hre : ∀ n, B ≤ (s n).re)
    (hs : Filter.Tendsto (fun n ↦ ‖s n‖) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ viscousTransfer η (ε n) (s n)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [viscousTransfer_def, norm_inv]
  exact tendsto_inv_atTop_zero.comp (tendsto_norm_viscousTransferDenom_atTop hη hε hre hs)

/-- No sequence $s_n \in \mathcal{S}_{\eta,\varepsilon_n}$ with bounded $|\varepsilon_n| \le E$ and
$\mathrm{Re}(s_n) \ge B$ can satisfy $\|s_n\| \to +\infty$. -/
theorem not_tendsto_norm_atTop_of_mem_viscousClosedLoopSpectrum {η B : ℝ} (hη : 0 < η)
    {ε : ℕ → ℝ} (hε : ∃ E : ℝ, ∀ n, |ε n| ≤ E) {s : ℕ → ℂ}
    (hmem : ∀ n, s n ∈ viscousClosedLoopSpectrum η (ε n)) (hre : ∀ n, B ≤ (s n).re) :
    ¬ Filter.Tendsto (fun n ↦ ‖s n‖) Filter.atTop Filter.atTop := by
  intro hs
  have hf0 := tendsto_viscousTransfer_nhds_zero_of_norm_atTop hη hε hre hs
  have hf_norm0 := tendsto_zero_iff_norm_tendsto_zero.mp hf0
  have hfexp0 : Filter.Tendsto (fun n ↦ viscousTransfer η (ε n) (s n) * Complex.exp (-s n))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hf_norm0.mul_const (Real.exp (-B)))
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hre n])) (norm_nonneg _)
  have hchar_lim : Filter.Tendsto
      (fun n ↦ viscousTransfer η (ε n) (s n) ^ 2 -
        viscousTransfer η (ε n) (s n) * Complex.exp (-s n) - 1)
      Filter.atTop (nhds (-1 : ℂ)) := by
    simpa using ((hf0.pow 2).sub hfexp0).sub (tendsto_const_nhds (x := (1 : ℂ)))
  have hchar_zero : Filter.Tendsto
      (fun n ↦ viscousTransfer η (ε n) (s n) ^ 2 -
        viscousTransfer η (ε n) (s n) * Complex.exp (-s n) - 1)
      Filter.atTop (nhds (0 : ℂ)) := by
    rw [funext fun n ↦ mem_viscousClosedLoopSpectrum_iff.mp (hmem n)]
    exact tendsto_const_nhds
  have h01 : (0 : ℂ) = -1 := tendsto_nhds_unique hchar_zero hchar_lim
  norm_num at h01

/-- Uniform norm bound on right-half-plane slices of `viscousClosedLoopSpectrum η ε` across bounded
velocity perturbations $|\varepsilon| \le E$ for fixed $\eta > 0$. -/
theorem exists_norm_bound_viscousClosedLoopSpectrum {η : ℝ} (hη : 0 < η) (B E : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, |ε| ≤ E →
      ∀ s ∈ viscousClosedLoopSpectrum η ε, B ≤ s.re → ‖s‖ ≤ R := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ p : ℝ × ℂ,
      |p.1| ≤ E ∧ p.2 ∈ viscousClosedLoopSpectrum η p.1 ∧ B ≤ p.2.re ∧ (n : ℝ) < ‖p.2‖ := by
    intro n
    obtain ⟨ε, hε, s, hs, hre, hgt⟩ := h (n : ℝ) (Nat.cast_nonneg n)
    exact ⟨(ε, s), hε, hs, hre, hgt⟩
  choose p hp using hex
  exact not_tendsto_norm_atTop_of_mem_viscousClosedLoopSpectrum hη
    ⟨E, fun n ↦ (hp n).1⟩ (fun n ↦ (hp n).2.1) (fun n ↦ (hp n).2.2.1)
    (Filter.tendsto_atTop_mono (fun n ↦ (hp n).2.2.2.le) tendsto_natCast_atTop_atTop)

/-- For every $\eta > 0$ and $\varepsilon \in \mathbb{R}$, the closed-loop spectrum
`viscousClosedLoopSpectrum η ε` is a closed subset of $\mathbb{C}$. -/
theorem isClosed_viscousClosedLoopSpectrum {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    IsClosed (viscousClosedLoopSpectrum η ε) := by
  have hset : viscousClosedLoopSpectrum η ε =
      {s : ℂ | 1 - viscousTransferDenom η ε s * Complex.exp (-s) -
        viscousTransferDenom η ε s ^ 2 = 0} :=
    Set.ext fun s ↦ viscousClosedLoopSpectrum_iff_denom η ε s
  rw [hset]
  have hD : Continuous (fun s : ℂ ↦ viscousTransferDenom η ε s) :=
    (continuous_viscousTransferDenom hη.ne').comp (continuous_const.prodMk continuous_id)
  exact isClosed_eq
    ((continuous_const.sub (hD.mul (Complex.continuous_exp.comp continuous_neg))).sub (hD.pow 2))
    continuous_const

/-- For every $\eta > 0$, $\varepsilon \in \mathbb{R}$, and $B \in \mathbb{R}$, the right-half-plane
slice $\{s \in \mathcal{S}_{\eta,\varepsilon} \mid B \le \mathrm{Re}(s)\}$ is compact. -/
theorem isCompact_viscousClosedLoopSpectrum_inter_re_ge {η : ℝ} (hη : 0 < η) (ε B : ℝ) :
    IsCompact {s ∈ viscousClosedLoopSpectrum η ε | B ≤ s.re} := by
  obtain ⟨R, _, hR⟩ := exists_norm_bound_viscousClosedLoopSpectrum hη B |ε|
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((isClosed_viscousClosedLoopSpectrum hη ε).inter
      (isClosed_le continuous_const Complex.continuous_re)) ?_
  rintro s ⟨hs, hre⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hR ε le_rfl s hs hre

/-- Every closed-loop spectrum $\mathcal{S}_{\eta,\varepsilon}$ with $\eta > 0$ contains at least
one purely real eigenvalue $x_0 \in \mathbb{R}$. -/
theorem exists_real_mem_viscousClosedLoopSpectrum {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    ∃ x₀ : ℝ, (x₀ : ℂ) ∈ viscousClosedLoopSpectrum η ε := by
  obtain ⟨x₁, hx₁_neg, hD₁⟩ := exists_real_viscousTransferDenom_eq_zero hη ε
  let d : ℝ → ℝ := fun x ↦ (viscousTransferDenom η ε (x : ℂ)).re
  let g : ℝ → ℝ := fun x ↦ 1 - d x * Real.exp (-x) - d x ^ 2
  have hd_eq : ∀ x : ℝ, viscousTransferDenom η ε (x : ℂ) = (d x : ℂ) := fun x ↦
    Complex.ext (by simp [d]) (by simp [viscousTransferDenom_im_ofReal η ε x hη])
  have hd_cont : Continuous d :=
    Complex.continuous_re.comp ((continuous_viscousTransferDenom hη.ne').comp
      (continuous_const.prodMk Complex.continuous_ofReal))
  have hg_cont : Continuous g :=
    (continuous_const.sub (hd_cont.mul (Real.continuous_exp.comp continuous_neg))).sub
      (hd_cont.pow 2)
  have hg_x₁ : g x₁ = 1 := by simp [g, d, hD₁]
  have hseq_norm : Filter.Tendsto (fun n : ℕ ↦ ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hD_atTop := tendsto_norm_viscousTransferDenom_atTop (B := 0) hη
    (ε := fun _ ↦ ε) ⟨|ε|, fun _ ↦ le_rfl⟩
    (s := fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ))
    (fun n ↦ by rw [Complex.ofReal_re]; positivity) hseq_norm
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hD_atTop 2).exists
  set X : ℝ := (N : ℝ) + 1
  have hX_pos : 0 < X := by positivity
  have hdX_pos : 0 < d X := viscousTransferDenom_re_pos_of_pos hη ε hX_pos
  have hdX_ge : 2 ≤ d X := by
    have hnorm : ‖viscousTransferDenom η ε (X : ℂ)‖ = d X := by
      rw [hd_eq X, Complex.norm_real, Real.norm_of_nonneg hdX_pos.le]
    linarith [hN]
  have hg_X : g X ≤ 0 := by
    simp only [g]
    nlinarith [mul_pos hdX_pos (Real.exp_pos (-X))]
  obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc' (by linarith : x₁ ≤ X) hg_cont.continuousOn
    ⟨hg_X, by rw [hg_x₁]; norm_num⟩
  refine ⟨x₀, (viscousClosedLoopSpectrum_iff_denom η ε (x₀ : ℂ)).mpr ?_⟩
  rw [hd_eq x₀, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [show (1 : ℂ) - (d x₀ : ℂ) * ((Real.exp (-x₀) : ℝ) : ℂ) - (d x₀ : ℂ) ^ 2 =
    ((g x₀ : ℝ) : ℂ) by simp only [g]; push_cast; ring, hx₀, Complex.ofReal_zero]

/-- For every $\eta > 0$ and $\varepsilon \in \mathbb{R}$, the closed-loop spectrum
`viscousClosedLoopSpectrum η ε` is nonempty. -/
theorem nonempty_viscousClosedLoopSpectrum {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    (viscousClosedLoopSpectrum η ε).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_real_mem_viscousClosedLoopSpectrum hη ε
  exact ⟨(x₀ : ℂ), hx₀⟩

/-- For every $\eta > 0$, the unperturbed closed-loop spectrum `unperturbedSpectrum η` is
nonempty. -/
theorem nonempty_unperturbedSpectrum {η : ℝ} (hη : 0 < η) :
    (unperturbedSpectrum η).Nonempty :=
  nonempty_viscousClosedLoopSpectrum hη 0

/-- For every $\eta > 0$ and $\varepsilon \in \mathbb{R}$, the maximal spectral abscissa
`viscousMaxAbscissa η ε` is the greatest element of `Complex.re '' viscousClosedLoopSpectrum η ε`
(in particular, the supremum is finite and attained at an eigenvalue in
`viscousClosedLoopSpectrum η ε`). -/
theorem isGreatest_re_viscousClosedLoopSpectrum {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    IsGreatest (Complex.re '' viscousClosedLoopSpectrum η ε) (viscousMaxAbscissa η ε) := by
  obtain ⟨s₀, hs₀⟩ := nonempty_viscousClosedLoopSpectrum hη ε
  let K : Set ℂ := {s ∈ viscousClosedLoopSpectrum η ε | s₀.re ≤ s.re}
  have hK_comp : IsCompact K := isCompact_viscousClosedLoopSpectrum_inter_re_ge hη ε s₀.re
  obtain ⟨sStar, hsStar, hmax⟩ :=
    hK_comp.exists_isMaxOn ⟨s₀, hs₀, le_rfl⟩ Complex.continuous_re.continuousOn
  have hs₀_le : s₀.re ≤ sStar.re := hmax ⟨hs₀, le_rfl⟩
  have hgreatest_s : IsGreatest (Complex.re '' viscousClosedLoopSpectrum η ε) sStar.re := by
    refine ⟨⟨sStar, hsStar.1, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s₀.re s.re with hge | hlt
    · exact hmax ⟨hs, hge⟩
    · exact hlt.le.trans hs₀_le
  rwa [viscousMaxAbscissa_def, hgreatest_s.csSup_eq]

/-- For every $\eta > 0$, `unperturbedMaxAbscissa η` is the greatest element of
`Complex.re '' unperturbedSpectrum η`. -/
theorem isGreatest_re_unperturbedSpectrum {η : ℝ} (hη : 0 < η) :
    IsGreatest (Complex.re '' unperturbedSpectrum η) (unperturbedMaxAbscissa η) :=
  isGreatest_re_viscousClosedLoopSpectrum hη 0

/-- For every $\eta > 0$ and $\varepsilon \in \mathbb{R}$, the set of real parts of
`viscousClosedLoopSpectrum η ε` is bounded above. -/
theorem bddAbove_re_viscousClosedLoopSpectrum {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    BddAbove (Complex.re '' viscousClosedLoopSpectrum η ε) :=
  (isGreatest_re_viscousClosedLoopSpectrum hη ε).bddAbove

/-- For every $\eta > 0$, the set of real parts of `unperturbedSpectrum η` is bounded above. -/
theorem bddAbove_re_unperturbedSpectrum {η : ℝ} (hη : 0 < η) :
    BddAbove (Complex.re '' unperturbedSpectrum η) :=
  bddAbove_re_viscousClosedLoopSpectrum hη 0

/-- For every $\eta > 0$ and $\varepsilon \in \mathbb{R}$, there exists an eigenvalue
$s \in \mathcal{S}_{\eta,\varepsilon}$ attaining $\mathrm{Re}(s) = \sigma_{\eta,\varepsilon}$. -/
theorem exists_mem_viscousClosedLoopSpectrum_re_eq {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    ∃ s ∈ viscousClosedLoopSpectrum η ε, s.re = viscousMaxAbscissa η ε :=
  (isGreatest_re_viscousClosedLoopSpectrum hη ε).1

/-- For every $\eta > 0$, there exists an eigenvalue $s \in \mathcal{S}_\eta$ attaining
$\mathrm{Re}(s) = \sigma_\eta$. -/
theorem exists_mem_unperturbedSpectrum_re_eq {η : ℝ} (hη : 0 < η) :
    ∃ s ∈ unperturbedSpectrum η, s.re = unperturbedMaxAbscissa η :=
  exists_mem_viscousClosedLoopSpectrum_re_eq hη 0

/-- Every eigenvalue $s \in \mathcal{S}_{\eta,\varepsilon}$ with $\eta > 0$ satisfies
$\mathrm{Re}(s) \le \sigma_{\eta,\varepsilon}$. -/
theorem le_viscousMaxAbscissa_of_mem {η : ℝ} (hη : 0 < η) {ε : ℝ} {s : ℂ}
    (hs : s ∈ viscousClosedLoopSpectrum η ε) :
    s.re ≤ viscousMaxAbscissa η ε :=
  (isGreatest_re_viscousClosedLoopSpectrum hη ε).2 ⟨s, hs, rfl⟩

/-- Every eigenvalue $s \in \mathcal{S}_\eta$ with $\eta > 0$ satisfies
$\mathrm{Re}(s) \le \sigma_\eta$. -/
theorem le_unperturbedMaxAbscissa_of_mem {η : ℝ} (hη : 0 < η) {s : ℂ}
    (hs : s ∈ unperturbedSpectrum η) :
    s.re ≤ unperturbedMaxAbscissa η :=
  le_viscousMaxAbscissa_of_mem hη hs

/-- For $\eta > 0$, an upper bound $\sigma_{\eta,\varepsilon} \le M$ holds if and only if every
$s \in \mathcal{S}_{\eta,\varepsilon}$ satisfies $\mathrm{Re}(s) \le M$. -/
theorem viscousMaxAbscissa_le_iff {η : ℝ} (hη : 0 < η) (ε M : ℝ) :
    viscousMaxAbscissa η ε ≤ M ↔ ∀ s ∈ viscousClosedLoopSpectrum η ε, s.re ≤ M := by
  refine ⟨fun hM s hs ↦ (le_viscousMaxAbscissa_of_mem hη hs).trans hM, fun h ↦ ?_⟩
  obtain ⟨s, hs, hre⟩ := exists_mem_viscousClosedLoopSpectrum_re_eq hη ε
  rw [← hre]
  exact h s hs

/-- For $\eta > 0$, a strict lower bound $M < \sigma_{\eta,\varepsilon}$ holds if and only if there
exists $s \in \mathcal{S}_{\eta,\varepsilon}$ with $M < \mathrm{Re}(s)$. -/
theorem lt_viscousMaxAbscissa_iff {η : ℝ} (hη : 0 < η) (ε M : ℝ) :
    M < viscousMaxAbscissa η ε ↔ ∃ s ∈ viscousClosedLoopSpectrum η ε, M < s.re := by
  rw [← not_le, viscousMaxAbscissa_le_iff hη]
  push Not
  rfl

/-- For $\eta > 0$, an upper bound $\sigma_\eta \le M$ holds if and only if every
$s \in \mathcal{S}_\eta$ satisfies $\mathrm{Re}(s) \le M$. -/
theorem unperturbedMaxAbscissa_le_iff {η : ℝ} (hη : 0 < η) (M : ℝ) :
    unperturbedMaxAbscissa η ≤ M ↔ ∀ s ∈ unperturbedSpectrum η, s.re ≤ M :=
  viscousMaxAbscissa_le_iff hη 0 M

/-- For $\eta > 0$, a strict lower bound $M < \sigma_\eta$ holds if and only if there exists
$s \in \mathcal{S}_\eta$ with $M < \mathrm{Re}(s)$. -/
theorem lt_unperturbedMaxAbscissa_iff {η : ℝ} (hη : 0 < η) (M : ℝ) :
    M < unperturbedMaxAbscissa η ↔ ∃ s ∈ unperturbedSpectrum η, M < s.re :=
  lt_viscousMaxAbscissa_iff hη 0 M

end Papers.arxiv_2212_04879
