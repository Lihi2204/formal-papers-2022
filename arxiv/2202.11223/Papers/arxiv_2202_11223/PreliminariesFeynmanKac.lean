module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.HypoellipticDiffusion.HormanderCondition
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Preliminaries and Feynman–Kac Moment Closure for Random Scalar Advection-Diffusion

This module formalizes Sections 2 and 3 of Jared C. Bronski, Lingyun Ding, and Richard M.
McLaughlin, *"Correlation function of a random scalar field evolving with a rapidly fluctuating
Gaussian process"* (`arXiv:2202.11223v1`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2202_11223.nPointProductFamily`, `Papers.arxiv_2202_11223.nPointProduct`,
  `Papers.arxiv_2202_11223.nPointCorrelatorFamily`, `Papers.arxiv_2202_11223.nPointCorrelator`,
  `Papers.arxiv_2202_11223.variance_eq_nPointCorrelator_two_sub_sq`,
  `Papers.arxiv_2202_11223.centralMoment_three_eq_nPointCorrelator`: $N$-point product
  observables, $N$-point correlation functions, and recovery of the mean, variance, and third
  central moment from the first three correlation functions.
- `Papers.arxiv_2202_11223.slotLiftOp`, `Papers.arxiv_2202_11223.nPointSumOp`,
  `Papers.arxiv_2202_11223.SolvesSpatialEvolution`,
  `Papers.arxiv_2202_11223.solvesSpatialEvolution_nPointProductFamily`,
  `Papers.arxiv_2202_11223.solvesSpatialEvolution_nPointProduct`,
  `Papers.arxiv_2202_11223.flattenConfig`, `Papers.arxiv_2202_11223.unflattenConfig`,
  `Papers.arxiv_2202_11223.laplacian_comp_unflattenConfig`: slotwise lifting of spatial linear
  operators, isometric flattening into $\mathbb{R}^{N d}$, and the enlarged-space product evolution
  equation.
- `Papers.arxiv_2202_11223.advectionOp`, `Papers.arxiv_2202_11223.advectionDiffusionOp`,
  `Papers.arxiv_2202_11223.whiteNoiseMomentOp`, `Papers.arxiv_2202_11223.repairedItoDriftVec`,
  `Papers.arxiv_2202_11223.printedEq7DriftVec`,
  `Papers.arxiv_2202_11223.backwardSDEItoGenerator`,
  `Papers.arxiv_2202_11223.itoGenerator_repaired_eq_whiteNoiseMomentOp`,
  `Papers.arxiv_2202_11223.stratonovichDiffusionOp_eq_whiteNoiseMomentOp`,
  `Papers.arxiv_2202_11223.itoGenerator_printedEq7_eq_whiteNoiseMomentOp_add`: Euclidean
  advection and white-noise moment-closure operators, Stratonovich-to-Itô drift conversion, and
  infinitesimal generator equivalence.
- `Papers.arxiv_2202_11223.strainFlow2D`, `Papers.arxiv_2202_11223.spatialDiv_strainFlow2D`,
  `Papers.arxiv_2202_11223.printed_eq7_drift_discrepancy_strainFlow`: 2D incompressible strain
  flow $\mathbf{v}(x, y) = (x, -y)$ witnessing the missing factor of $1/2$ in the printed Itô drift
  term.
- `Papers.arxiv_2202_11223.solvesSpatialEvolution_nPointWhiteNoiseMomentOp_iff`,
  `Papers.arxiv_2202_11223.linearShearFlow`, `Papers.arxiv_2202_11223.majdaShearAdvectionOp`,
  `Papers.arxiv_2202_11223.majdaShearMomentOp`,
  `Papers.arxiv_2202_11223.nPointWhiteNoiseMomentOp_linearShearFlow_eq_majda`: enlarged-space
  time-dependent $N$-point moment-closure equivalence and specialization to Majda's $N$-point
  linear-shear operator.

## Source correspondence

- Section 2 (Equations (1)–(2)): `nPointProductFamily`, `nPointProduct`,
  `nPointCorrelator`, `slotLiftOp`, `nPointSumOp`, `SolvesSpatialEvolution`,
  `solvesSpatialEvolution_nPointProductFamily`, `solvesSpatialEvolution_nPointProduct`.
- Section 3 (Equations (3)–(9)): `advectionOp`,
  `advectionDiffusionOp`, `whiteNoiseMomentOp`, `repairedItoDriftVec`, `printedEq7DriftVec`,
  `backwardSDEItoGenerator`, `itoGenerator_repaired_eq_whiteNoiseMomentOp`,
  `stratonovichDiffusionOp_eq_whiteNoiseMomentOp`, `majdaShearMomentOp`,
  `nPointWhiteNoiseMomentOp_linearShearFlow_eq_majda`.
  Note: display Equation (9) (`MomentClosure.tex` line 226) writes $\sum_{j=1}^N y \partial_{x_j}$,
  omitting the coordinate subscript $j$ on $y_j$ that is written explicitly three lines above in
  prose line 223 ($\sum_{j=1}^N y_j \partial_{x_j}$); `majdaShearAdvectionOp` formalizes the
  faithful $N$-point operator $\sum_{j=1}^N y_j \partial_{x_j}$ (agreeing identically when $N = 1$).

## Formalization Notes

- Section 3, display Equation (7) (`MomentClosure.tex` line 214, `arXiv:2202.11223v1`): in
  converting the backward Stratonovich SDE $\mathrm{d}\mathbf{X}(s) = -g \mathbf{v}(\mathbf{X}(s),
  t - s) \circ \mathrm{d}\tilde{B}(s) + \sqrt{2\kappa}\,\mathrm{d}\mathbf{B}(s)$ into Itô form,
  writes the drift term as $g^2 (\nabla \mathbf{v})\mathbf{v}\,\mathrm{d}t$ (also writing
  $\mathrm{d}t$ for $\mathrm{d}s$), omitting the Stratonovich-to-Itô factor of $1/2$. The repaired
  drift vector $\frac{1}{2} g^2 (D\mathbf{v})\mathbf{v}$ (`repairedItoDriftVec`) produces Equation
  (8) (`itoGenerator_repaired_eq_whiteNoiseMomentOp`), whereas the printed drift vector
  (`printedEq7DriftVec`) adds an extra $\frac{1}{2} g^2 ((D\mathbf{v})\mathbf{v}) \cdot \nabla\Psi$
  term (`itoGenerator_printedEq7_eq_whiteNoiseMomentOp_add`), witnessed on the smooth 2D
  incompressible strain flow $\mathbf{v}(x, y) = (x, -y)$ by
  `printed_eq7_drift_discrepancy_strainFlow` ($5 \neq 4$ at $(1, 0)$ for $\Psi(x, y) = x^2$,
  $\kappa = g = 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set PaperLib.Analysis.PDE
open TauCeti.Probability
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### Section 2: $N$-Point Products, Correlation Functions, and Enlarged Evolution Equations -/

section Section2Preliminaries

/-- Factorized $N$-point product observable $\Theta(\mathbf{x}_1, \dots, \mathbf{x}_N, t) =
\prod_{j=1}^N T_j(\mathbf{x}_j, t)$ for a family of $N$ scalar fields sharing a common evolution
operator with possibly distinct initial profiles. -/
@[expose] def nPointProductFamily {E : Type*} {N : ℕ} (T : Fin N → E → ℝ → ℝ)
    (xs : Fin N → E) (t : ℝ) : ℝ :=
  ∏ j : Fin N, T j (xs j) t

theorem nPointProductFamily_def {E : Type*} {N : ℕ} (T : Fin N → E → ℝ → ℝ) :
    nPointProductFamily T = fun xs t ↦ ∏ j : Fin N, T j (xs j) t := rfl

@[simp, grind =]
theorem nPointProductFamily_apply {E : Type*} {N : ℕ} (T : Fin N → E → ℝ → ℝ)
    (xs : Fin N → E) (t : ℝ) :
    nPointProductFamily T xs t = ∏ j : Fin N, T j (xs j) t := rfl

@[grind =]
theorem nPointProductFamily_zero {E : Type*} (T : Fin 0 → E → ℝ → ℝ)
    (xs : Fin 0 → E) (t : ℝ) : nPointProductFamily T xs t = 1 := by simp

@[grind =]
theorem nPointProductFamily_one {E : Type*} (T : Fin 1 → E → ℝ → ℝ)
    (xs : Fin 1 → E) (t : ℝ) : nPointProductFamily T xs t = T 0 (xs 0) t := by simp

/-- Equal-field $N$-point product observable $\Theta(\mathbf{x}_1, \dots, \mathbf{x}_N, t) =
\prod_{j=1}^N T(\mathbf{x}_j, t)$. -/
@[expose] def nPointProduct {E : Type*} (N : ℕ) (T : E → ℝ → ℝ) (xs : Fin N → E) (t : ℝ) : ℝ :=
  ∏ j : Fin N, T (xs j) t

theorem nPointProduct_def {E : Type*} (N : ℕ) (T : E → ℝ → ℝ) :
    nPointProduct N T = fun xs t ↦ ∏ j : Fin N, T (xs j) t := rfl

@[simp, grind =]
theorem nPointProduct_apply {E : Type*} (N : ℕ) (T : E → ℝ → ℝ) (xs : Fin N → E) (t : ℝ) :
    nPointProduct N T xs t = ∏ j : Fin N, T (xs j) t := rfl

theorem nPointProduct_eq_family {E : Type*} (N : ℕ) (T : E → ℝ → ℝ) :
    nPointProduct N T = nPointProductFamily (fun _ : Fin N ↦ T) := rfl

@[grind =]
theorem nPointProduct_zero {E : Type*} (T : E → ℝ → ℝ) (xs : Fin 0 → E) (t : ℝ) :
    nPointProduct 0 T xs t = 1 := by simp

@[grind =]
theorem nPointProduct_one {E : Type*} (T : E → ℝ → ℝ) (xs : Fin 1 → E) (t : ℝ) :
    nPointProduct 1 T xs t = T (xs 0) t := by simp

/-- Ensemble-averaged $N$-point correlation function for a family of random scalar fields
$T_j : \Omega \to E \to \mathbb{R} \to \mathbb{R}$ sharing the same random operator realization:
$\Psi_N(\mathbf{x}_1, \dots, \mathbf{x}_N, t) = \int_\Omega \prod_{j=1}^N T_j(\omega, \mathbf{x}_j,
t)\,\mathrm{d}P(\omega)$. -/
@[expose] def nPointCorrelatorFamily {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (T : Fin N → Ω → E → ℝ → ℝ) (xs : Fin N → E) (t : ℝ) : ℝ :=
  ∫ ω_, ∏ j : Fin N, T j ω_ (xs j) t ∂P

theorem nPointCorrelatorFamily_def {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (T : Fin N → Ω → E → ℝ → ℝ) :
    nPointCorrelatorFamily P T = fun xs t ↦ ∫ ω_, ∏ j : Fin N, T j ω_ (xs j) t ∂P := rfl

@[simp, grind =]
theorem nPointCorrelatorFamily_apply {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (T : Fin N → Ω → E → ℝ → ℝ) (xs : Fin N → E) (t : ℝ) :
    nPointCorrelatorFamily P T xs t = ∫ ω_, ∏ j : Fin N, T j ω_ (xs j) t ∂P := rfl

/-- Ensemble-averaged $N$-point correlation function $\Psi_N(\mathbf{x}_1, \dots, \mathbf{x}_N, t)
= \mathbb{E}\bigl[\prod_{j=1}^N T(\omega, \mathbf{x}_j, t)\bigr]$ of a random scalar field $T$. -/
@[expose] def nPointCorrelator {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (T : Ω → E → ℝ → ℝ) (xs : Fin N → E) (t : ℝ) : ℝ :=
  ∫ ω_, nPointProduct N (T ω_) xs t ∂P

theorem nPointCorrelator_def {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (T : Ω → E → ℝ → ℝ) :
    nPointCorrelator P N T = fun xs t ↦ ∫ ω_, ∏ j : Fin N, T ω_ (xs j) t ∂P := rfl

@[simp, grind =]
theorem nPointCorrelator_apply {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (T : Ω → E → ℝ → ℝ) (xs : Fin N → E) (t : ℝ) :
    nPointCorrelator P N T xs t = ∫ ω_, ∏ j : Fin N, T ω_ (xs j) t ∂P := rfl

theorem nPointCorrelator_eq_family {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (T : Ω → E → ℝ → ℝ) :
    nPointCorrelator P N T = nPointCorrelatorFamily P (fun _ : Fin N ↦ T) := rfl

@[grind =]
theorem nPointCorrelator_zero {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Ω → E → ℝ → ℝ) (xs : Fin 0 → E) (t : ℝ) :
    nPointCorrelator P 0 T xs t = 1 := by
  simp [nPointCorrelator_apply]

@[grind =]
theorem nPointCorrelator_one {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → E → ℝ → ℝ) (xs : Fin 1 → E) (t : ℝ) :
    nPointCorrelator P 1 T xs t = ∫ ω_, T ω_ (xs 0) t ∂P := by simp

/-- At coincident points $\mathbf{x}_j = \mathbf{x}$, the $N$-point correlation function equals the
$N$-th raw moment $\mathbb{E}[T(\mathbf{x}, t)^N]$. -/
theorem nPointCorrelator_const {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (T : Ω → E → ℝ → ℝ) (x : E) (t : ℝ) :
    nPointCorrelator P N T (fun _ ↦ x) t = ∫ ω_, (T ω_ x t) ^ N ∂P := by simp

/-- The $2$-point correlation function minus the product of $1$-point means recovers the spatial
two-point covariance $\mathrm{Cov}(T(\mathbf{x}_1, t), T(\mathbf{x}_2, t))$. -/
theorem covariance_eq_nPointCorrelator_two_sub {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → E → ℝ → ℝ} {x₁ x₂ : E} {t : ℝ}
    (h₁ : MemLp (fun ω_ ↦ T ω_ x₁ t) 2 P) (h₂ : MemLp (fun ω_ ↦ T ω_ x₂ t) 2 P) :
    cov[fun ω_ ↦ T ω_ x₁ t, fun ω_ ↦ T ω_ x₂ t; P] =
      nPointCorrelator P 2 T ![x₁, x₂] t -
        nPointCorrelator P 1 T ![x₁] t * nPointCorrelator P 1 T ![x₂] t := by
  rw [covariance_eq_sub h₁ h₂, nPointCorrelator_apply, nPointCorrelator_one, nPointCorrelator_one]
  simp [Fin.prod_univ_two]

/-- Coincident-point specialization: the variance $\mathrm{Var}(T(\mathbf{x}, t))$ is determined by
the $1$-point and $2$-point correlation functions. -/
theorem variance_eq_nPointCorrelator_two_sub_sq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → E → ℝ → ℝ} {x : E} {t : ℝ}
    (h : MemLp (fun ω_ ↦ T ω_ x t) 2 P) :
    Var[fun ω_ ↦ T ω_ x t; P] =
      nPointCorrelator P 2 T (fun _ ↦ x) t - (nPointCorrelator P 1 T (fun _ ↦ x) t) ^ 2 := by
  have hcov := covariance_eq_nPointCorrelator_two_sub h h
  rw [covariance_self h.aemeasurable] at hcov
  have h2 : (![x, x] : Fin 2 → E) = fun _ ↦ x := by ext i; fin_cases i <;> rfl
  have h1 : (![x] : Fin 1 → E) = fun _ ↦ x := by ext i; fin_cases i; rfl
  rw [h2, h1, ← sq] at hcov
  exact hcov

/-- The third central moment $\mathbb{E}[(T(\mathbf{x}, t) - \mathbb{E}[T(\mathbf{x}, t)])^3]$
governing the skewness of $T(\mathbf{x}, t)$ is an explicit polynomial in the first three
correlation functions at coincident points. -/
theorem centralMoment_three_eq_nPointCorrelator {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → E → ℝ → ℝ} {x : E} {t : ℝ}
    (h : MemLp (fun ω_ ↦ T ω_ x t) 3 P) :
    centralMoment (fun ω_ ↦ T ω_ x t) 3 P =
      nPointCorrelator P 3 T (fun _ ↦ x) t -
        3 * nPointCorrelator P 2 T (fun _ ↦ x) t * nPointCorrelator P 1 T (fun _ ↦ x) t +
        2 * (nPointCorrelator P 1 T (fun _ ↦ x) t) ^ 3 := by
  let X : Ω → ℝ := fun ω_ ↦ T ω_ x t
  let μ : ℝ := ∫ ω_, X ω_ ∂P
  have hX1 : Integrable X P := h.integrable (by norm_num)
  have hX2 : Integrable (fun ω_ ↦ (X ω_) ^ 2) P :=
    (h.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
  have hX3 : Integrable (fun ω_ ↦ (X ω_) ^ 3) P := by
    have hnorm := h.integrable_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    refine hnorm.mono' (h.aestronglyMeasurable.pow 3) (ae_of_all _ fun ω_ ↦ ?_)
    have h3 : ENNReal.toReal 3 = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast, norm_pow]
  change ∫ ω_, (X ω_ - μ) ^ 3 ∂P = _
  have hexp : (fun ω_ ↦ (X ω_ - μ) ^ 3) =
      fun ω_ ↦ (X ω_) ^ 3 - 3 * μ * (X ω_) ^ 2 + (3 * μ ^ 2 * X ω_ - μ ^ 3) := by
    ext ω_; ring
  have hint1 : Integrable (fun ω_ ↦ X ω_ ^ 3 - 3 * μ * X ω_ ^ 2) P :=
    hX3.sub (hX2.const_mul (3 * μ))
  have hint2 : Integrable (fun ω_ ↦ 3 * μ ^ 2 * X ω_ - μ ^ 3) P :=
    (hX1.const_mul (3 * μ ^ 2)).sub (integrable_const (μ ^ 3))
  rw [hexp, integral_add hint1 hint2, integral_sub hX3 (hX2.const_mul (3 * μ)),
    integral_sub (hX1.const_mul (3 * μ ^ 2)) (integrable_const (μ ^ 3)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [nPointCorrelator_const, nPointCorrelator_const, nPointCorrelator_const]
  simp only [pow_one]
  change (∫ ω_, X ω_ ^ 3 ∂P) - 3 * μ * (∫ ω_, X ω_ ^ 2 ∂P) + (3 * μ ^ 2 * μ - μ ^ 3) =
    (∫ ω_, X ω_ ^ 3 ∂P) - 3 * (∫ ω_, X ω_ ^ 2 ∂P) * μ + 2 * μ ^ 3
  ring

/-- Lifts a spatial operator $A : (E \to \mathbb{R}) \to (E \to \mathbb{R})$ to act on the $j$-th
coordinate slot of an $N$-point function $\Phi : (\mathrm{Fin}\,N \to E) \to \mathbb{R}$ while
holding all other coordinates $\mathbf{x}_k$ ($k \neq j$) fixed. -/
@[expose] def slotLiftOp {E : Type*} {N : ℕ} (j : Fin N) (A : (E → ℝ) → (E → ℝ))
    (Φ : (Fin N → E) → ℝ) (xs : Fin N → E) : ℝ :=
  A (fun y ↦ Φ (Function.update xs j y)) (xs j)

theorem slotLiftOp_def {E : Type*} {N : ℕ} (j : Fin N) (A : (E → ℝ) → (E → ℝ)) :
    slotLiftOp j A = fun Φ xs ↦ A (fun y ↦ Φ (Function.update xs j y)) (xs j) := rfl

@[simp, grind =]
theorem slotLiftOp_apply {E : Type*} {N : ℕ} (j : Fin N) (A : (E → ℝ) → (E → ℝ))
    (Φ : (Fin N → E) → ℝ) (xs : Fin N → E) :
    slotLiftOp j A Φ xs = A (fun y ↦ Φ (Function.update xs j y)) (xs j) := rfl

/-- Sum $\sum_{j=1}^N A(\partial_{\mathbf{x}_j})$ of slot-lifted spatial operators across all $N$
configuration coordinates. -/
@[expose] def nPointSumOp {E : Type*} (N : ℕ) (A : (E → ℝ) → (E → ℝ))
    (Φ : (Fin N → E) → ℝ) (xs : Fin N → E) : ℝ :=
  ∑ j : Fin N, slotLiftOp j A Φ xs

theorem nPointSumOp_def {E : Type*} (N : ℕ) (A : (E → ℝ) → (E → ℝ)) :
    nPointSumOp N A = fun Φ xs ↦ ∑ j : Fin N, slotLiftOp j A Φ xs := rfl

@[simp, grind =]
theorem nPointSumOp_apply {E : Type*} (N : ℕ) (A : (E → ℝ) → (E → ℝ))
    (Φ : (Fin N → E) → ℝ) (xs : Fin N → E) :
    nPointSumOp N A Φ xs = ∑ j : Fin N, slotLiftOp j A Φ xs := rfl

@[grind =]
theorem nPointSumOp_zero {E : Type*} (A : (E → ℝ) → (E → ℝ))
    (Φ : (Fin 0 → E) → ℝ) (xs : Fin 0 → E) :
    nPointSumOp 0 A Φ xs = 0 := by
  simp [nPointSumOp_apply]

/-- On a factorized product $\Phi(\mathbf{x}_1, \dots, \mathbf{x}_N) = \prod_{k=1}^N f_k(x_k)$, any
homogeneously linear spatial operator $A$ lifted to slot $j$ acts on $f_j$ and multiplies by
$\prod_{k \neq j} f_k(x_k)$. -/
theorem slotLiftOp_prod {E : Type*} {N : ℕ} (j : Fin N)
    {A : (E → ℝ) → (E → ℝ)} (f : Fin N → E → ℝ) (xs : Fin N → E)
    (hsmul : ∀ c : ℝ, A (fun y ↦ c * f j y) (xs j) = c * A (f j) (xs j)) :
    slotLiftOp j A (fun zs ↦ ∏ k : Fin N, f k (zs k)) xs =
      A (f j) (xs j) * ∏ k ∈ Finset.univ.erase j, f k (xs k) := by
  let rest : ℝ := ∏ k ∈ Finset.univ.erase j, f k (xs k)
  have hslice : (fun y ↦ ∏ k : Fin N, f k (Function.update xs j y k)) = fun y ↦ rest * f j y := by
    ext y; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have hrest : (∏ k ∈ Finset.univ.erase j, f k (Function.update xs j y k)) = rest :=
      Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest, mul_comm]
  rw [slotLiftOp_apply, hslice, hsmul rest, mul_comm]

/-- Classical pointwise evolution equation $\partial_t T(\mathbf{x}, t) =
(A(t) T(\cdot, t))(\mathbf{x})$ with initial datum $T(\mathbf{x}, 0) = T_I(\mathbf{x})$
(Section 2, Equation (1)). -/
structure SolvesSpatialEvolution {E : Type*} (A : ℝ → (E → ℝ) → (E → ℝ))
    (T : E → ℝ → ℝ) (T_I : E → ℝ) : Prop where
  differentiable_time : ∀ (x : E) (t : ℝ), DifferentiableAt ℝ (fun s ↦ T x s) t
  evol_eq : ∀ (x : E) (t : ℝ), deriv (fun s ↦ T x s) t = A t (fun y ↦ T y t) x
  init_eq : ∀ x : E, T x 0 = T_I x

/-- **Enlarged-space $N$-point product evolution theorem** (Section 2, Equation (2)): if each scalar
field $T_j$ solves $\partial_t T_j = A(t) T_j$ with initial condition $T_{I, j}$ and $A(t)$ commutes
with constant scalar multiplication on the spatial profiles $T_j(\cdot, t)$, then
$\Theta(\mathbf{x}_1, \dots, \mathbf{x}_N, t) = \prod_{j=1}^N T_j(\mathbf{x}_j, t)$ solves
$\partial_t \Theta = \sum_{j=1}^N (\mathrm{slotLiftOp}\,j\,(A(t))\,\Theta)$ with initial condition
$\Theta(\mathbf{x}_1, \dots, \mathbf{x}_N, 0) = \prod_{j=1}^N T_{I, j}(\mathbf{x}_j)$. -/
theorem solvesSpatialEvolution_nPointProductFamily {E : Type*} {N : ℕ}
    {A : ℝ → (E → ℝ) → (E → ℝ)} {T : Fin N → E → ℝ → ℝ} {T_I : Fin N → E → ℝ}
    (hT : ∀ j : Fin N, SolvesSpatialEvolution A (T j) (T_I j))
    (hA_smul : ∀ (t : ℝ) (j : Fin N) (c : ℝ) (x : E),
      A t (fun y ↦ c * T j y t) x = c * A t (fun y ↦ T j y t) x) :
    SolvesSpatialEvolution (fun t ↦ nPointSumOp N (A t))
      (nPointProductFamily T) (fun xs ↦ ∏ j : Fin N, T_I j (xs j)) where
  differentiable_time xs t := by
    have hd : HasDerivAt (fun s ↦ ∏ j : Fin N, T j (xs j) s)
        (∑ j : Fin N, (∏ k ∈ Finset.univ.erase j, T k (xs k) t) *
          deriv (fun s ↦ T j (xs j) s) t) t := by
      simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun j s ↦ T j (xs j) s)
        (fun j _ ↦ ((hT j).differentiable_time (xs j) t).hasDerivAt)
    exact hd.differentiableAt
  evol_eq xs t := by
    classical
    have hd : HasDerivAt (fun s ↦ ∏ j : Fin N, T j (xs j) s)
        (∑ j : Fin N, (∏ k ∈ Finset.univ.erase j, T k (xs k) t) *
          deriv (fun s ↦ T j (xs j) s) t) t := by
      simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun j s ↦ T j (xs j) s)
        (fun j _ ↦ ((hT j).differentiable_time (xs j) t).hasDerivAt)
    rw [nPointProductFamily_def, hd.deriv, nPointSumOp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hT j).evol_eq (xs j) t,
      slotLiftOp_prod j (fun k y ↦ T k y t) xs (fun c ↦ hA_smul t j c (xs j)), mul_comm]
  init_eq xs := by
    simp only [nPointProductFamily_apply, (hT _).init_eq]

/-- Equal-field specialization of Equation (2) for $\Theta(\mathbf{x}_1, \dots, \mathbf{x}_N, t) =
\prod_{j=1}^N T(\mathbf{x}_j, t)$. -/
theorem solvesSpatialEvolution_nPointProduct {E : Type*} (N : ℕ)
    {A : ℝ → (E → ℝ) → (E → ℝ)} {T : E → ℝ → ℝ} {T_I : E → ℝ}
    (hT : SolvesSpatialEvolution A T T_I)
    (hA_smul : ∀ (t : ℝ) (c : ℝ) (x : E),
      A t (fun y ↦ c * T y t) x = c * A t (fun y ↦ T y t) x) :
    SolvesSpatialEvolution (fun t ↦ nPointSumOp N (A t))
      (nPointProduct N T) (fun xs ↦ ∏ j : Fin N, T_I (xs j)) :=
  solvesSpatialEvolution_nPointProductFamily (fun _ ↦ hT) (fun t _ c x ↦ hA_smul t c x)

/-! ### Isometric Flattening of $N$-Point Configurations into $\mathbb{R}^{N d}$ -/

/-- Flattens an $N$-point spatial configuration $(\mathbf{x}_1, \dots, \mathbf{x}_N) \in
(\mathbb{R}^d)^N$ into a single Euclidean vector in $\mathbb{R}^{N d}$ via `finProdFinEquiv`. -/
@[expose] def flattenConfig {N d : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (N * d)) :=
  (WithLp.equiv 2 (Fin (N * d) → ℝ)).symm fun k ↦
    xs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Unflattens a vector in $\mathbb{R}^{N d}$ into an $N$-point configuration in
$(\mathbb{R}^d)^N$. -/
@[expose] def unflattenConfig {N d : ℕ} (X : EuclideanSpace ℝ (Fin (N * d))) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ X (finProdFinEquiv (j, i))

@[simp, grind =]
theorem flattenConfig_apply {N d : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (k : Fin (N * d)) :
    flattenConfig xs k = xs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp, grind =]
theorem unflattenConfig_apply {N d : ℕ} (X : EuclideanSpace ℝ (Fin (N * d)))
    (j : Fin N) (i : Fin d) :
    unflattenConfig X j i = X (finProdFinEquiv (j, i)) := rfl

@[simp]
theorem unflattenConfig_flattenConfig {N d : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    unflattenConfig (flattenConfig xs) = xs := by
  ext j i
  simp [unflattenConfig_apply, flattenConfig_apply]

@[simp]
theorem flattenConfig_unflattenConfig {N d : ℕ} (X : EuclideanSpace ℝ (Fin (N * d))) :
    flattenConfig (unflattenConfig X) = X := by
  ext k
  change (unflattenConfig X (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 = X k
  rw [unflattenConfig_apply, Equiv.apply_symm_apply]

/-- Linear equivalence `(Fin N → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N * d))`
realizing the enlarged Euclidean coordinate space of Section 2. -/
@[expose] def unflattenConfigCLM (N d : ℕ) :
    EuclideanSpace ℝ (Fin (N * d)) →L[ℝ] (Fin N → EuclideanSpace ℝ (Fin d)) :=
  ContinuousLinearMap.pi fun j ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, i)))

@[simp]
theorem unflattenConfigCLM_apply {N d : ℕ} (X : EuclideanSpace ℝ (Fin (N * d))) :
    unflattenConfigCLM N d X = unflattenConfig X := by
  ext j i
  rfl

theorem contDiff_unflattenConfig {N d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (unflattenConfig (N := N) (d := d)) := by
  have heq : unflattenConfig (N := N) (d := d) = unflattenConfigCLM N d := by
    ext X j i; rfl
  rw [heq]
  exact (unflattenConfigCLM N d).contDiff

/-- Squared-norm isometry of `flattenConfig`: $\lVert \mathrm{flattenConfig}(\mathbf{x}_1, \dots,
\mathbf{x}_N)\rVert^2 = \sum_{j=1}^N \lVert \mathbf{x}_j\rVert^2$. -/
theorem norm_sq_flattenConfig {N d : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖flattenConfig xs‖ ^ 2 = ∑ j : Fin N, ‖xs j‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← finProdFinEquiv.sum_comp, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [flattenConfig_apply]

/-- Coordinate partial derivatives on the flattened space $\mathbb{R}^{N d}$ match slot-lifted
coordinate partial derivatives on $(\mathbb{R}^d)^N$ for differentiable observables. -/
theorem partialDeriv_comp_unflattenConfig {N d : ℕ}
    {Φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} {xs : Fin N → EuclideanSpace ℝ (Fin d)}
    (j : Fin N) (i : Fin d)
    (hΦ : DifferentiableAt ℝ Φ xs) :
    partialDeriv (finProdFinEquiv (j, i)) (Φ ∘ unflattenConfig) (flattenConfig xs) =
      slotLiftOp j (partialDeriv i) Φ xs := by
  have hcomp : HasFDerivAt (Φ ∘ unflattenConfig)
      ((fderiv ℝ Φ xs).comp (unflattenConfigCLM N d)) (flattenConfig xs) := by
    have hu : HasFDerivAt (unflattenConfig (N := N) (d := d)) (unflattenConfigCLM N d)
        (flattenConfig xs) := by
      have heq : unflattenConfig (N := N) (d := d) = unflattenConfigCLM N d := by ext X k l; rfl
      rw [heq]; exact (unflattenConfigCLM N d).hasFDerivAt
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (unflattenConfig (flattenConfig xs)))
        (unflattenConfig (flattenConfig xs)) := by
      rw [unflattenConfig_flattenConfig]; exact hΦ.hasFDerivAt
    simpa [unflattenConfig_flattenConfig] using hΦ'.comp (flattenConfig xs) hu
  let updCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin N → EuclideanSpace ℝ (Fin d)) :=
    ContinuousLinearMap.pi fun k ↦ if k = j then ContinuousLinearMap.id ℝ _ else 0
  have hupd : HasFDerivAt (fun y ↦ Function.update xs j y) updCLM (xs j) := by
    have heq : (fun y ↦ Function.update xs j y) =
        fun y ↦ Function.update xs j 0 + updCLM y := by
      ext y k i'
      by_cases hk : k = j
      · subst hk; simp [updCLM]
      · simp [updCLM, hk]
    rw [heq]
    simpa using updCLM.hasFDerivAt.const_add (Function.update xs j 0)
  have hslice : HasFDerivAt (fun y ↦ Φ (Function.update xs j y))
      ((fderiv ℝ Φ xs).comp updCLM) (xs j) := by
    have h0 : Function.update xs j (xs j) = xs := Function.update_eq_self j xs
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ xs) (Function.update xs j (xs j)) :=
      h0.symm ▸ hΦ.hasFDerivAt
    exact hΦ0.comp (xs j) hupd
  rw [partialDeriv_apply, hcomp.fderiv, slotLiftOp_apply, partialDeriv_apply, hslice.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  congr 1
  ext k l
  by_cases hk : k = j
  · subst hk
    simp only [unflattenConfigCLM_apply, unflattenConfig_apply, updCLM,
      ContinuousLinearMap.pi_apply, ite_true, ContinuousLinearMap.id_apply]
    change (EuclideanSpace.single (finProdFinEquiv (k, i)) (1 : ℝ)) (finProdFinEquiv (k, l)) =
      (EuclideanSpace.single i (1 : ℝ)) l
    simp only [PiLp.single_apply]
    by_cases hl : l = i
    · subst hl; simp
    · have hne : finProdFinEquiv (k, l) ≠ finProdFinEquiv (k, i) :=
        fun h ↦ hl (Prod.mk.inj (finProdFinEquiv.injective h)).2
      simp [hl, hne]
  · change (EuclideanSpace.single (finProdFinEquiv (j, i)) (1 : ℝ)) (finProdFinEquiv (k, l)) =
      (updCLM (EuclideanSpace.single i (1 : ℝ)) k) l
    simp only [updCLM, ContinuousLinearMap.pi_apply, hk, ite_false, zero_apply, PiLp.single_apply]
    have hne : finProdFinEquiv (k, l) ≠ finProdFinEquiv (j, i) :=
      fun h ↦ hk (Prod.mk.inj (finProdFinEquiv.injective h)).1
    simp [hne]

/-- The Euclidean Laplacian on the enlarged coordinate space $\mathbb{R}^{N d}$ equals the $N$-point
sum of slotwise Laplacians $\sum_{j=1}^N \Delta_{\mathbf{x}_j}$ (Section 2, line 168 & Equation
(2)). -/
theorem laplacian_comp_unflattenConfig {N d : ℕ}
    {Φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} {xs : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 2 Φ) :
    Δ (Φ ∘ unflattenConfig) (flattenConfig xs) = nPointSumOp N (fun f ↦ Δ f) Φ xs := by
  have hcomp_cd : ContDiff ℝ 2 (Φ ∘ unflattenConfig) := hΦ.comp contDiff_unflattenConfig
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcomp_cd.contDiffAt,
    ← finProdFinEquiv.sum_comp, ← Finset.univ_product_univ, Finset.sum_product, nPointSumOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let updMap : EuclideanSpace ℝ (Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun y ↦ Function.update xs j y
  have hupd_cd : ContDiff ℝ 2 updMap := by
    let updCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin N → EuclideanSpace ℝ (Fin d)) :=
      ContinuousLinearMap.pi fun k ↦ if k = j then ContinuousLinearMap.id ℝ _ else 0
    have heq : updMap = fun y ↦ Function.update xs j 0 + updCLM y := by
      ext y k l; by_cases hk : k = j <;> [ (subst hk; simp [updMap, updCLM]);
        simp [updMap, updCLM, hk] ]
    rw [heq]; exact contDiff_const.add updCLM.contDiff
  have hslice_cd : ContDiff ℝ 2 (fun y ↦ Φ (Function.update xs j y)) := hΦ.comp hupd_cd
  rw [slotLiftOp_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hslice_cd.contDiffAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfirst : partialDeriv (finProdFinEquiv (j, i)) (Φ ∘ unflattenConfig) =
      (fun zs ↦ slotLiftOp j (partialDeriv i) Φ zs) ∘ unflattenConfig := by
    ext X
    simpa [flattenConfig_unflattenConfig] using
      partialDeriv_comp_unflattenConfig j i (hΦ.differentiable two_ne_zero (unflattenConfig X))
  have hslot_diff : Differentiable ℝ (fun zs ↦ slotLiftOp j (partialDeriv i) Φ zs) := by
    have hEq : (fun zs ↦ slotLiftOp j (partialDeriv i) Φ zs) = fun zs ↦
        partialDeriv (finProdFinEquiv (j, i)) (Φ ∘ unflattenConfig) (flattenConfig zs) := by
      ext zs; exact (partialDeriv_comp_unflattenConfig j i
        (hΦ.differentiable two_ne_zero zs)).symm
    rw [hEq]
    have hcd1 : ContDiff ℝ 1 (partialDeriv (finProdFinEquiv (j, i)) (Φ ∘ unflattenConfig)) :=
      hcomp_cd.partialDeriv (m := 1) le_rfl _
    let flatCLM : (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin (N * d)) :=
      (EuclideanSpace.equiv (Fin (N * d)) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv.symm k).2).comp
            (ContinuousLinearMap.proj (finProdFinEquiv.symm k).1))
    have hflat : flattenConfig (N := N) (d := d) = flatCLM := by ext zs k; rfl
    rw [hflat]
    exact (hcd1.differentiable one_ne_zero).comp flatCLM.differentiable
  rw [hfirst, partialDeriv_comp_unflattenConfig j i (hslot_diff xs)]
  simp only [slotLiftOp_apply]
  congr 1
  ext y
  have hy_eq : (fun y' ↦ Φ (Function.update (Function.update xs j y) j y')) =
      fun y' ↦ Φ (Function.update xs j y') := by
    ext y'; congr 1; ext k; by_cases hk : k = j <;> simp [Function.update, hk]
  rw [hy_eq, Function.update_self]

end Section2Preliminaries

/-! ### Section 3: Advection-Diffusion, Stratonovich-to-Itô Conversion, and Generator Identity -/

section Section3Generators

/-- Euclidean directional advection operator $(\mathbf{v} \cdot \nabla f)(\mathbf{x}) =
\langle \mathbf{v}(\mathbf{x}), \nabla f(\mathbf{x})\rangle_{\mathbb{R}} =
\sum_{i=1}^d v_i(\mathbf{x}) \partial_{x_i} f(\mathbf{x})$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def advectionOp {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v x, spatialGrad f x⟫_ℝ

theorem advectionOp_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    advectionOp v f = fun x ↦ ⟪v x, spatialGrad f x⟫_ℝ := rfl

@[simp, grind =]
theorem advectionOp_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionOp v f x = ⟪v x, spatialGrad f x⟫_ℝ := rfl

/-- Coordinate expansion $(\mathbf{v} \cdot \nabla f)(\mathbf{x}) =
\sum_{i=1}^d v_i(\mathbf{x}) \partial_{x_i} f(\mathbf{x})$. -/
theorem advectionOp_eq_sum_partialDeriv {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionOp v f x = ∑ i : Fin d, v x i * partialDeriv i f x := by
  rw [advectionOp_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, spatialGrad_apply, mul_comm]

/-- At any differentiability point of $f$, `advectionOp v f x` agrees with both `fderiv ℝ f x (v x)`
and `ProbabilityTheory.vecFieldAct v f x`. -/
theorem advectionOp_eq_fderiv {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (_hf : DifferentiableAt ℝ f x) :
    advectionOp v f x = fderiv ℝ f x (v x) := by
  rw [advectionOp_apply, spatialGrad_eq_gradient, inner_gradient_right, conj_trivial]

theorem advectionOp_eq_vecFieldAct {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    advectionOp v f x = vecFieldAct v f x := by
  rw [advectionOp_eq_fderiv v hf, vecFieldAct_eq_fderiv v hf]

@[grind =]
theorem advectionOp_zero_right {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    advectionOp v 0 x = 0 := by
  rw [advectionOp_eq_sum_partialDeriv]; simp

theorem advectionOp_const {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    advectionOp v (fun _ ↦ c) x = 0 := by
  rw [advectionOp_eq_sum_partialDeriv]; simp

theorem advectionOp_const_mul {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    advectionOp v (fun y ↦ c * f y) x = c * advectionOp v f x := by
  rw [advectionOp_eq_sum_partialDeriv, advectionOp_eq_sum_partialDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (fun y ↦ c * f y) = fun y ↦ c • f y := rfl
  rw [hc, partialDeriv_const_smul i c hf, smul_eq_mul]
  ring

theorem advectionOp_add {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    advectionOp v (fun y ↦ f y + g y) x = advectionOp v f x + advectionOp v g x := by
  simp_rw [advectionOp_eq_sum_partialDeriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_add i hf hg, mul_add]

theorem advectionOp_mul {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    advectionOp v (fun y ↦ f y * g y) x =
      advectionOp v f x * g x + f x * advectionOp v g x := by
  simp_rw [advectionOp_eq_sum_partialDeriv, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_fun_mul i hf hg]; ring

/-- Spatial advection-diffusion evolution operator $A(\partial_{\mathbf{x}}, t) T = \kappa \Delta T
- \xi(t) (\mathbf{v}(\cdot, t) \cdot \nabla T)$ corresponding to Equation (3)
(: $\partial_t T + \xi(t)\mathbf{v}\cdot\nabla T = \kappa \Delta
T$). -/
@[expose] def advectionDiffusionOp {d : ℕ} (κ ξ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ * (Δ f) x - ξ * advectionOp v f x

theorem advectionDiffusionOp_def {d : ℕ} (κ ξ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    advectionDiffusionOp κ ξ v = fun f x ↦ κ * (Δ f) x - ξ * advectionOp v f x := rfl

@[simp, grind =]
theorem advectionDiffusionOp_apply {d : ℕ} (κ ξ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionDiffusionOp κ ξ v f x = κ * (Δ f) x - ξ * advectionOp v f x := rfl

/-- Scalar homogeneity of `advectionDiffusionOp` on $C^2$ scalar profiles, enabling immediate
application of Section 2's $N$-point product evolution theorem
(`solvesSpatialEvolution_nPointProduct`). -/
theorem advectionDiffusionOp_const_mul {d : ℕ} (κ ξ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    advectionDiffusionOp κ ξ v (fun y ↦ c * f y) x =
      c * advectionDiffusionOp κ ξ v f x := by
  have hdf : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hΔ : (Δ (fun y ↦ c * f y)) x = c * (Δ f) x := by
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
    have h1 : (Δ (fun y ↦ c * f y)) x =
        ∑ i : Fin d, partialDeriv i (partialDeriv i (fun y ↦ c • f y)) x := by
      simpa [smul_eq_mul] using laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.const_smul c)
    rw [h1, laplacian_eq_sum_partialDeriv_of_contDiffAt hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : partialDeriv i (fun y ↦ c • f y) =ᶠ[𝓝 x] fun y ↦ c • partialDeriv i f y := by
      filter_upwards [hev] with y hy
      exact partialDeriv_const_smul i c (hy.differentiableAt (by norm_num))
    have hdi : DifferentiableAt ℝ (partialDeriv i f) x :=
      (hf.partialDeriv (m := 1) (by norm_num) i).differentiableAt (by norm_num)
    rw [partialDeriv_congr_nhds i hpi, partialDeriv_const_smul i c hdi, smul_eq_mul]
  rw [advectionDiffusionOp_apply, advectionDiffusionOp_apply, hΔ, advectionOp_const_mul v c hdf]
  ring

/-- White-noise moment-closure differential operator
$(M_{\kappa, g, \mathbf{v}} \Psi)(\mathbf{x}) = \kappa \Delta \Psi(\mathbf{x}) +
\frac{g^2}{2} (\mathbf{v} \cdot \nabla)^2 \Psi(\mathbf{x})$ from Section 3, Equation (8). -/
@[expose] def whiteNoiseMomentOp {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ * (Δ Ψ) x + (g ^ 2 / 2) * advectionOp v (advectionOp v Ψ) x

theorem whiteNoiseMomentOp_def {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    whiteNoiseMomentOp κ g v =
      fun Ψ x ↦ κ * (Δ Ψ) x + (g ^ 2 / 2) * advectionOp v (advectionOp v Ψ) x := rfl

@[simp, grind =]
theorem whiteNoiseMomentOp_apply {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    whiteNoiseMomentOp κ g v Ψ x =
      κ * (Δ Ψ) x + (g ^ 2 / 2) * advectionOp v (advectionOp v Ψ) x := rfl

@[grind =]
theorem whiteNoiseMomentOp_zero_right {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    whiteNoiseMomentOp κ g v 0 x = 0 := by
  have h0 : advectionOp v (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
    ext y; exact advectionOp_zero_right v y
  have hΔ : (Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) x = 0 := by
    change (Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))) x = 0
    rw [laplacian_const]; rfl
  rw [whiteNoiseMomentOp_apply, hΔ, h0, advectionOp_zero_right]
  ring

theorem whiteNoiseMomentOp_const {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    whiteNoiseMomentOp κ g v (fun _ ↦ c) x = 0 := by
  have hc : advectionOp v (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
    ext y; exact advectionOp_const v c y
  have hΔ : (Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c)) x = 0 :=
    congrFun (laplacian_const (c := c)) x
  rw [whiteNoiseMomentOp_apply, hΔ, hc, advectionOp_zero_right]
  ring

/-- Coordinate expansion of the Fréchet directional derivative $(D\mathbf{v}(\mathbf{x}))
\mathbf{v}(\mathbf{x}) = (\mathrm{gradMatrix}\,\mathbf{v}(\mathbf{x})) \mathbf{v}(\mathbf{x})$. -/
theorem fderiv_self_apply_coord {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) (j : Fin d) :
    fderiv ℝ v x (v x) j = ∑ i : Fin d, v x i * partialDeriv i (fun y ↦ v y j) x := by
  have hbasis : v x = ∑ i : Fin d, v x i • EuclideanSpace.single i 1 := by
    ext k
    have hk := _root_.map_sum (EuclideanSpace.proj (𝕜 := ℝ) k)
      (fun i : Fin d ↦ v x i • EuclideanSpace.single i (1 : ℝ)) Finset.univ
    change (v x) k = (∑ i : Fin d, v x i • EuclideanSpace.single i (1 : ℝ)) k
    rw [show (∑ i : Fin d, v x i • EuclideanSpace.single i (1 : ℝ)) k =
      ∑ i : Fin d, (v x i • EuclideanSpace.single i (1 : ℝ)) k from hk]
    simp [PiLp.single_apply]
  conv_lhs => rw [hbasis]
  rw [map_sum]
  have hj := _root_.map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
    (fun i : Fin d ↦ fderiv ℝ v x (v x i • EuclideanSpace.single i 1)) Finset.univ
  rw [show (∑ i : Fin d, fderiv ℝ v x (v x i • EuclideanSpace.single i 1)) j =
    ∑ i : Fin d, fderiv ℝ v x (v x i • EuclideanSpace.single i 1) j from hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, ← partialDeriv_apply, partialDeriv_proj i j hv]

/-- **Product-rule expansion of iterated advection** $(\mathbf{v} \cdot \nabla)^2 \Psi(\mathbf{x})$:
$(\mathbf{v} \cdot \nabla)(\mathbf{v} \cdot \nabla \Psi)(\mathbf{x}) =
\langle (D\mathbf{v}(\mathbf{x}))\mathbf{v}(\mathbf{x}), \nabla \Psi(\mathbf{x})\rangle +
\sum_{i, j=1}^d v_i(\mathbf{x}) v_j(\mathbf{x}) \partial_{x_i} \partial_{x_j} \Psi(\mathbf{x})$. -/
theorem advectionOp_self_comp {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) (hΨ : ContDiffAt ℝ 2 Ψ x) :
    advectionOp v (advectionOp v Ψ) x =
      ⟪fderiv ℝ v x (v x), spatialGrad Ψ x⟫_ℝ +
        ∑ i : Fin d, ∑ j : Fin d, v x i * v x j * partialDeriv i (partialDeriv j Ψ) x := by
  have hadv_eq : advectionOp v Ψ = fun y ↦ ∑ j : Fin d, v y j * partialDeriv j Ψ y := by
    ext y; exact advectionOp_eq_sum_partialDeriv v Ψ y
  have hvj : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ v y j) x :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv
  have hdΨj : ∀ j : Fin d, DifferentiableAt ℝ (partialDeriv j Ψ) x :=
    fun j ↦ (hΨ.partialDeriv (m := 1) (by norm_num) j).differentiableAt (by norm_num)
  rw [advectionOp_eq_sum_partialDeriv, hadv_eq]
  have hsum : (∑ i : Fin d, v x i *
        partialDeriv i (fun y ↦ ∑ j : Fin d, v y j * partialDeriv j Ψ y) x) =
      ∑ i : Fin d, ∑ j : Fin d,
        (v x i * partialDeriv i (fun y ↦ v y j) x * partialDeriv j Ψ x +
          v x i * v x j * partialDeriv i (partialDeriv j Ψ) x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_j : partialDeriv i (fun y ↦ ∑ j : Fin d, v y j * partialDeriv j Ψ y) x =
        ∑ j : Fin d, partialDeriv i (fun y ↦ v y j * partialDeriv j Ψ y) x :=
      partialDeriv_sum (f := fun j y ↦ v y j * partialDeriv j Ψ y) Finset.univ i
        (fun j _ ↦ (hvj j).mul (hdΨj j))
    rw [hsum_j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_fun_mul i (hvj j) (hdΨj j)]; ring
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, spatialGrad_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_self_apply_coord hv j]
  change (∑ i : Fin d, v x i * partialDeriv i (fun y ↦ v y j) x * partialDeriv j Ψ x) =
    partialDeriv j Ψ x * ∑ i : Fin d, v x i * partialDeriv i (fun y ↦ v y j) x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Repaired Stratonovich-to-Itô drift vector** $\mathbf{b}_{\mathrm{It\hat{o}}}(\mathbf{x}) =
\frac{1}{2} g^2 (D\mathbf{v}(\mathbf{x}))\mathbf{v}(\mathbf{x})$ for the backward Stratonovich SDE
$\mathrm{d}\mathbf{X}(s) = -g \mathbf{v}(\mathbf{X}(s)) \circ \mathrm{d}\tilde{B}(s) +
\sqrt{2\kappa}\,\mathrm{d}\mathbf{B}(s)$ (Equation (6)). -/
@[expose] def repairedItoDriftVec {d : ℕ} (g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (g ^ 2 / 2) • fderiv ℝ v x (v x)

theorem repairedItoDriftVec_def {d : ℕ} (g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    repairedItoDriftVec g v = fun x ↦ (g ^ 2 / 2) • fderiv ℝ v x (v x) := rfl

@[simp, grind =]
theorem repairedItoDriftVec_apply {d : ℕ} (g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    repairedItoDriftVec g v x = (g ^ 2 / 2) • fderiv ℝ v x (v x) := rfl

/-- **Printed Equation (7) drift vector** $g^2 (D\mathbf{v}(\mathbf{x}))\mathbf{v}(\mathbf{x})$ from
`MomentClosure.tex` line 214, which omits the Stratonovich-to-Itô factor of $1/2$. -/
@[expose] def printedEq7DriftVec {d : ℕ} (g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (g ^ 2) • fderiv ℝ v x (v x)

theorem printedEq7DriftVec_def {d : ℕ} (g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    printedEq7DriftVec g v = fun x ↦ (g ^ 2) • fderiv ℝ v x (v x) := rfl

@[simp, grind =]
theorem printedEq7DriftVec_apply {d : ℕ} (g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    printedEq7DriftVec g v x = (g ^ 2) • fderiv ℝ v x (v x) := rfl

/-- Diffusion covariance matrix $A_{ij}(\mathbf{x}) = 2\kappa \delta_{ij} + g^2 v_i(\mathbf{x})
v_j(\mathbf{x})$ of $\mathrm{d}\mathbf{X}_s = \mathbf{b}(\mathbf{X}_s)\,\mathrm{d}s -
g\mathbf{v}(\mathbf{X}_s)\,\mathrm{d}\tilde{B}_s + \sqrt{2\kappa}\,\mathrm{d}\mathbf{B}_s$ for
independent $\tilde{B}$ and $\mathbf{B}$. -/
@[expose] def backwardSDECovarMatrix {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * κ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    Matrix.of fun i j ↦ g ^ 2 * v x i * v x j

@[simp, grind =]
theorem backwardSDECovarMatrix_apply {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    backwardSDECovarMatrix κ g v x i j =
      (2 * κ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j + g ^ 2 * v x i * v x j := rfl

theorem isSymm_backwardSDECovarMatrix {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (backwardSDECovarMatrix κ g v x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, backwardSDECovarMatrix_apply, Matrix.isSymm_one.apply i j]
  ring

/-- Infinitesimal generator $(L_{\mathbf{b}} \Psi)(\mathbf{x}) = \langle \mathbf{b}(\mathbf{x}),
\nabla \Psi(\mathbf{x})\rangle + \frac{1}{2} g^2 \sum_{i, j=1}^d v_i(\mathbf{x}) v_j(\mathbf{x})
\partial_{x_i} \partial_{x_j} \Psi(\mathbf{x}) + \kappa \Delta \Psi(\mathbf{x})$ of an Itô
diffusion $\mathrm{d}\mathbf{X}_s = \mathbf{b}(\mathbf{X}_s)\,\mathrm{d}s -
g\mathbf{v}(\mathbf{X}_s)\,\mathrm{d}\tilde{B}_s + \sqrt{2\kappa}\,\mathrm{d}\mathbf{B}_s$ driven by
independent Brownian motions $\tilde{B}$ and $\mathbf{B}$. -/
@[expose] def backwardSDEItoGenerator {d : ℕ} (κ g : ℝ)
    (b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b x, spatialGrad Ψ x⟫_ℝ +
    (g ^ 2 / 2) * (∑ i : Fin d, ∑ j : Fin d, v x i * v x j * partialDeriv i (partialDeriv j Ψ) x) +
    κ * (Δ Ψ) x

theorem backwardSDEItoGenerator_def {d : ℕ} (κ g : ℝ)
    (b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    backwardSDEItoGenerator κ g b v = fun Ψ x ↦
      ⟪b x, spatialGrad Ψ x⟫_ℝ +
        (g ^ 2 / 2) *
          (∑ i : Fin d, ∑ j : Fin d, v x i * v x j * partialDeriv i (partialDeriv j Ψ) x) +
        κ * (Δ Ψ) x := rfl

@[simp, grind =]
theorem backwardSDEItoGenerator_apply {d : ℕ} (κ g : ℝ)
    (b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    backwardSDEItoGenerator κ g b v Ψ x =
      ⟪b x, spatialGrad Ψ x⟫_ℝ +
        (g ^ 2 / 2) *
          (∑ i : Fin d, ∑ j : Fin d, v x i * v x j * partialDeriv i (partialDeriv j Ψ) x) +
        κ * (Δ Ψ) x := rfl

/-- Bridge from `backwardSDEItoGenerator` on `EuclideanSpace ℝ (Fin d)` to
`ProbabilityTheory.multivariateDiffusionGenerator` on `Fin d → ℝ` with covariance matrix
`backwardSDECovarMatrix`. -/
theorem backwardSDEItoGenerator_eq_multivariateDiffusionGenerator {d : ℕ} (κ g : ℝ)
    (b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hΨ : ContDiff ℝ 2 Ψ) :
    backwardSDEItoGenerator κ g b v Ψ x =
      multivariateDiffusionGenerator
        (fun y i ↦ b ((WithLp.equiv 2 (Fin d → ℝ)).symm y) i)
        (fun y ↦ backwardSDECovarMatrix κ g v ((WithLp.equiv 2 (Fin d → ℝ)).symm y))
        (fun y ↦ Ψ ((WithLp.equiv 2 (Fin d → ℝ)).symm y))
        (WithLp.equiv 2 (Fin d → ℝ) x) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hcp1 : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      DifferentiableAt ℝ f z →
      coordPartial i (fun y ↦ f (e.symm y)) (e z) = partialDeriv i f z := by
    intro f z i hf
    have hcomp : HasFDerivAt (fun y ↦ f (e.symm y))
        ((fderiv ℝ f z).comp e.symm.toContinuousLinearMap) (e z) := by
      have hz : e.symm (e z) = z := e.symm_apply_apply z
      exact (hz ▸ hf.hasFDerivAt).comp (e z) e.symm.hasFDerivAt
    rw [coordPartial_apply, hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, partialDeriv_apply]
    rfl
  have hcp2 : ∀ i j : Fin d,
      coordPartial i (coordPartial j (fun y ↦ Ψ (e.symm y))) (e x) =
        partialDeriv i (partialDeriv j Ψ) x := by
    intro i j
    have hfun : coordPartial j (fun y ↦ Ψ (e.symm y)) =
        fun y ↦ partialDeriv j Ψ (e.symm y) := by
      ext y
      simpa using hcp1 Ψ (e.symm y) j (hΨ.differentiable two_ne_zero (e.symm y))
    rw [hfun]
    have hdj : ContDiff ℝ 1 (partialDeriv j Ψ) := hΨ.partialDeriv (m := 1) le_rfl j
    exact hcp1 (partialDeriv j Ψ) x i (hdj.differentiable one_ne_zero x)
  rw [multivariateDiffusionGenerator_apply, backwardSDEItoGenerator_apply]
  have h1 : (∑ i : Fin d, b (e.symm (e x)) i * coordPartial i (fun y ↦ Ψ (e.symm y)) (e x)) =
      ⟪b x, spatialGrad Ψ x⟫_ℝ := by
    rw [e.symm_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, spatialGrad_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcp1 Ψ x i (hΨ.differentiable two_ne_zero x), mul_comm]
  have h2 : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        backwardSDECovarMatrix κ g v (e.symm (e x)) i j *
          coordPartial i (coordPartial j (fun y ↦ Ψ (e.symm y))) (e x)) =
      κ * (Δ Ψ) x +
        (g ^ 2 / 2) *
          ∑ i : Fin d, ∑ j : Fin d, v x i * v x j * partialDeriv i (partialDeriv j Ψ) x := by
    rw [e.symm_apply_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hΨ.contDiffAt]
    have hsplit : (∑ i : Fin d, ∑ j : Fin d,
          backwardSDECovarMatrix κ g v x i j *
            coordPartial i (coordPartial j (fun y ↦ Ψ (e.symm y))) (e x)) =
        (∑ i : Fin d, ∑ j : Fin d,
          2 * κ * (1 : Matrix (Fin d) (Fin d) ℝ) i j * partialDeriv i (partialDeriv j Ψ) x) +
        (∑ i : Fin d, ∑ j : Fin d,
          g ^ 2 * v x i * v x j * partialDeriv i (partialDeriv j Ψ) x) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcp2 i j, backwardSDECovarMatrix_apply]; ring
    rw [hsplit, mul_add]
    have hdiag : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          2 * κ * (1 : Matrix (Fin d) (Fin d) ℝ) i j * partialDeriv i (partialDeriv j Ψ) x) =
        κ * ∑ i : Fin d, partialDeriv i (partialDeriv i Ψ) x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrank1 : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          g ^ 2 * v x i * v x j * partialDeriv i (partialDeriv j Ψ) x) =
        g ^ 2 / 2 * ∑ i : Fin d, ∑ j : Fin d,
          v x i * v x j * partialDeriv i (partialDeriv j Ψ) x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiag, hrank1]
  change ⟪b x, spatialGrad Ψ x⟫_ℝ + _ + κ * (Δ Ψ) x =
    (∑ i : Fin d, b (e.symm (e x)) i * coordPartial i (fun y ↦ Ψ (e.symm y)) (e x)) +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        backwardSDECovarMatrix κ g v (e.symm (e x)) i j *
          coordPartial i (coordPartial j (fun y ↦ Ψ (e.symm y))) (e x)
  rw [h1, h2]
  ring

/-- **Repaired Equation (7) $\Rightarrow$ Equation (8) Generator Identity**: with the repaired
Stratonovich-to-Itô drift vector $\mathbf{b}_{\mathrm{It\hat{o}}}(\mathbf{x}) = \frac{1}{2} g^2
(D\mathbf{v}(\mathbf{x}))\mathbf{v}(\mathbf{x})$, the Itô generator of the backward SDE equals the
white-noise moment-closure operator $\kappa \Delta \Psi + \frac{g^2}{2}(\mathbf{v}\cdot\nabla)^2
\Psi$ (Equation (8)). -/
theorem itoGenerator_repaired_eq_whiteNoiseMomentOp {d : ℕ} (κ g : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) (hΨ : ContDiffAt ℝ 2 Ψ x) :
    backwardSDEItoGenerator κ g (repairedItoDriftVec g v) v Ψ x =
      whiteNoiseMomentOp κ g v Ψ x := by
  rw [backwardSDEItoGenerator_apply, repairedItoDriftVec_apply, real_inner_smul_left,
    whiteNoiseMomentOp_apply, advectionOp_self_comp hv hΨ]
  ring

/-- Diffusion vector fields of the zero-Stratonovich-drift backward SDE
$\mathrm{d}\mathbf{X}_s = -g \mathbf{v}(\mathbf{X}_s) \circ \mathrm{d}\tilde{B}_s +
\sqrt{2\kappa}\,\mathrm{d}\mathbf{B}_s$ (Equation (6)), indexed by `Option (Fin d)` where `none`
is the white-noise flow channel $-g \mathbf{v}$ and `some i` is the $i$-th molecular diffusion
channel $\sqrt{2\kappa}\,\mathbf{e}_i$. -/
@[expose] def backwardSDEStratFields {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Option (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | none => fun x ↦ (-g) • v x
  | some i => fun _ ↦ Real.sqrt (2 * κ) • EuclideanSpace.single i 1

/-- **Stratonovich Generator Bridge (`Equation (6) = Equation (8)`)**: for $\kappa \ge 0$,
`ProbabilityTheory.stratonovichDiffusionOp` applied to the zero-drift diffusion vector fields of
Equation (6) equals `whiteNoiseMomentOp κ g v Ψ x`. -/
theorem stratonovichDiffusionOp_eq_whiteNoiseMomentOp {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : Differentiable ℝ v) (hΨ : ContDiff ℝ 2 Ψ) :
    stratonovichDiffusionOp 0 (backwardSDEStratFields κ g v) Ψ x =
      whiteNoiseMomentOp κ g v Ψ x := by
  rw [stratonovichDiffusionOp_apply, Fintype.sum_option]
  have hz : vecFieldAct (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) Ψ x = 0 := by
    rw [vecFieldAct_eq_fderiv _ (hΨ.differentiable two_ne_zero x)]; simp
  have hnone_fn : vecFieldAct (backwardSDEStratFields κ g v none) Ψ =
      fun y ↦ (-g) * advectionOp v Ψ y := by
    ext y
    change vecFieldAct ((-g) • v) Ψ y = -g * advectionOp v Ψ y
    rw [vecFieldAct_smul_left (-g) v (hΨ.differentiable two_ne_zero y),
      ← advectionOp_eq_vecFieldAct v (hΨ.differentiable two_ne_zero y)]
  have hadv_diff : DifferentiableAt ℝ (advectionOp v Ψ) x := by
    have heq : advectionOp v Ψ = fun y ↦ ∑ j : Fin d, v y j * partialDeriv j Ψ y := by
      ext y; exact advectionOp_eq_sum_partialDeriv v Ψ y
    rw [heq]
    exact DifferentiableAt.fun_sum fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x (hv x)).mul
        ((hΨ.partialDeriv (m := 1) le_rfl j).differentiable one_ne_zero x)
  have hnone : vecFieldAct (backwardSDEStratFields κ g v none)
        (vecFieldAct (backwardSDEStratFields κ g v none) Ψ) x =
      g ^ 2 * advectionOp v (advectionOp v Ψ) x := by
    rw [hnone_fn, vecFieldAct_const_mul]
    change -g * vecFieldAct ((-g) • v) (advectionOp v Ψ) x = _
    rw [vecFieldAct_smul_left (-g) v hadv_diff, ← advectionOp_eq_vecFieldAct v hadv_diff]
    ring
  have hsome : ∀ i : Fin d,
      vecFieldAct (backwardSDEStratFields κ g v (some i))
        (vecFieldAct (backwardSDEStratFields κ g v (some i)) Ψ) x =
      2 * κ * partialDeriv i (partialDeriv i Ψ) x := by
    intro i
    have h1 : vecFieldAct (backwardSDEStratFields κ g v (some i)) Ψ =
        fun y ↦ Real.sqrt (2 * κ) * partialDeriv i Ψ y := by
      ext y
      dsimp [backwardSDEStratFields]
      rw [vecFieldAct_eq_fderiv _ (hΨ.differentiable two_ne_zero y), map_smul, smul_eq_mul,
        ← partialDeriv_apply]
    have hdi : DifferentiableAt ℝ (partialDeriv i Ψ) x :=
      (hΨ.partialDeriv (m := 1) le_rfl i).differentiable one_ne_zero x
    rw [h1, vecFieldAct_const_mul]
    dsimp [backwardSDEStratFields]
    rw [vecFieldAct_eq_fderiv _ hdi, map_smul, smul_eq_mul, ← partialDeriv_apply]
    have hsq : Real.sqrt (2 * κ) * Real.sqrt (2 * κ) = 2 * κ :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (2 * κ) * (Real.sqrt (2 * κ) * partialDeriv i (partialDeriv i Ψ) x)
        = (Real.sqrt (2 * κ) * Real.sqrt (2 * κ)) *
            partialDeriv i (partialDeriv i Ψ) x := by ring
      _ = 2 * κ * partialDeriv i (partialDeriv i Ψ) x := by rw [hsq]
  rw [hz, zero_add, hnone]
  simp_rw [hsome, ← Finset.mul_sum, ← laplacian_eq_sum_partialDeriv_of_contDiffAt hΨ.contDiffAt,
    whiteNoiseMomentOp_apply]
  ring

/-- **Exact discrepancy of printed Equation (7)**: replacing `repairedItoDriftVec` by
`printedEq7DriftVec` adds the spurious first-order drift term
$\frac{1}{2} g^2 \langle (D\mathbf{v}(\mathbf{x}))\mathbf{v}(\mathbf{x}),
\nabla \Psi(\mathbf{x})\rangle$. -/
theorem itoGenerator_printedEq7_eq_whiteNoiseMomentOp_add {d : ℕ} (κ g : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) (hΨ : ContDiffAt ℝ 2 Ψ x) :
    backwardSDEItoGenerator κ g (printedEq7DriftVec g v) v Ψ x =
      whiteNoiseMomentOp κ g v Ψ x + (g ^ 2 / 2) * ⟪fderiv ℝ v x (v x), spatialGrad Ψ x⟫_ℝ := by
  rw [← itoGenerator_repaired_eq_whiteNoiseMomentOp κ g hv hΨ, backwardSDEItoGenerator_apply,
    backwardSDEItoGenerator_apply, printedEq7DriftVec_apply, repairedItoDriftVec_apply,
    real_inner_smul_left, real_inner_smul_left]
  ring

/-! ### 2D Incompressible Strain Flow Counterexample to Printed Equation (7) -/

/-- Helper constructing a point $(a, b) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

@[simp, grind =]
theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := by
  change (WithLp.toLp 2 ![a, b]) 0 = a; simp

@[simp, grind =]
theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := by
  change (WithLp.toLp 2 ![a, b]) 1 = b; simp

/-- Smooth 2D hyperbolic strain velocity field $\mathbf{v}(x, y) = (x, -y)$ studied in Section 1
and Section 6 of `arXiv:2202.11223v1`. -/
@[expose] def strainFlow2D (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (z 0) (-z 1)

@[simp, grind =]
theorem strainFlow2D_zero (z : EuclideanSpace ℝ (Fin 2)) : strainFlow2D z 0 = z 0 := by
  simp [strainFlow2D]

@[simp, grind =]
theorem strainFlow2D_one (z : EuclideanSpace ℝ (Fin 2)) : strainFlow2D z 1 = -z 1 := by
  simp [strainFlow2D]

private def strainMatrix2D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

private lemma strainFlow2D_eq_toEuclideanLin :
    strainFlow2D = fun z ↦ strainMatrix2D.toEuclideanLin z := by
  ext z i
  fin_cases i
  · change (strainFlow2D z) 0 = (strainMatrix2D.mulVec z.ofLp) 0
    simp [strainMatrix2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (strainFlow2D z) 1 = (strainMatrix2D.mulVec z.ofLp) 1
    simp [strainMatrix2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem contDiff_strainFlow2D {n : WithTop ℕ∞} : ContDiff ℝ n strainFlow2D := by
  rw [strainFlow2D_eq_toEuclideanLin]
  exact strainMatrix2D.toEuclideanLin.toContinuousLinearMap.contDiff

/-- `strainFlow2D` is divergence-free (incompressible): $\nabla \cdot \mathbf{v} = 1 - 1 = 0$. -/
theorem spatialDiv_strainFlow2D (z : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv strainFlow2D z = 0 := by
  rw [← trace_gradMatrix, strainFlow2D_eq_toEuclideanLin, gradMatrix_toEuclideanLin]
  simp [strainMatrix2D, Matrix.trace, Fin.sum_univ_two]

private lemma partialDeriv_fst_sq (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2) z =
      if i = 0 then 2 * z 0 else 0 := by
  have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2)
      ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
    simpa [nsmul_eq_mul] using hproj.pow 2
  rw [partialDeriv_apply, hsq.fderiv, smul_apply, smul_eq_mul]
  fin_cases i <;> simp

/-- **Concrete Counterexample to Printed Equation (7)**: on the smooth divergence-free 2D strain
flow $\mathbf{v}(x, y) = (x, -y)$ with $\kappa = 1$, $g = 1$, and smooth observable
$\Psi(x, y) = x^2$ at $(x, y) = (1, 0)$:
1. the white-noise moment-closure operator (Equation (8)) and the repaired Equation (7) Itô
   generator both evaluate to $4$;
2. the Itô generator using the printed Equation (7) drift $g^2 (D\mathbf{v})\mathbf{v}$ evaluates to
   $5 \neq 4$. -/
theorem printed_eq7_drift_discrepancy_strainFlow :
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
    (∀ z, spatialDiv strainFlow2D z = 0) ∧
      ContDiff ℝ ∞ strainFlow2D ∧
      ContDiff ℝ ∞ Ψ ∧
      whiteNoiseMomentOp 1 1 strainFlow2D Ψ z₀ = 4 ∧
      backwardSDEItoGenerator 1 1 (repairedItoDriftVec 1 strainFlow2D) strainFlow2D Ψ z₀ = 4 ∧
      backwardSDEItoGenerator 1 1 (printedEq7DriftVec 1 strainFlow2D) strainFlow2D Ψ z₀ = 5 ∧
      backwardSDEItoGenerator 1 1 (printedEq7DriftVec 1 strainFlow2D) strainFlow2D Ψ z₀ ≠
        whiteNoiseMomentOp 1 1 strainFlow2D Ψ z₀ := by
  intro Ψ z₀
  have hΨ_cd : ContDiff ℝ ∞ Ψ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2
  have hΨ_cd2 : ContDiff ℝ 2 Ψ := hΨ_cd.of_le (by norm_cast)
  have hv_diff : Differentiable ℝ strainFlow2D :=
    (contDiff_strainFlow2D (n := ∞)).differentiable (by simp)
  have hpd0 : partialDeriv 0 Ψ = fun z ↦ 2 * z 0 := by
    ext z; simpa [Ψ] using partialDeriv_fst_sq 0 z
  have hpd1 : partialDeriv 1 Ψ = 0 := by
    ext z; simpa [Ψ] using partialDeriv_fst_sq 1 z
  have hpd00 : ∀ z, partialDeriv 0 (partialDeriv 0 Ψ) z = 2 := by
    intro z
    have hsm : (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0) =
        fun z ↦ (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) := rfl
    rw [hpd0, hsm, partialDeriv_const_smul 0 2
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt,
      partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 z]
    simp
  have hΔ : (Δ Ψ) z₀ = 2 := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hΨ_cd2.contDiffAt, Fin.sum_univ_two,
      hpd00 z₀, hpd1, partialDeriv_zero]
    ring
  have hadv1 : advectionOp strainFlow2D Ψ = fun z ↦ 2 * (z 0) ^ 2 := by
    ext z
    rw [advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two, hpd0, hpd1]
    simp; ring
  have hadv2 : advectionOp strainFlow2D (advectionOp strainFlow2D Ψ) z₀ = 4 := by
    rw [hadv1, advectionOp_const_mul strainFlow2D 2 (hΨ_cd2.differentiable two_ne_zero z₀),
      hadv1]
    simp [z₀]; ring
  have hwn : whiteNoiseMomentOp 1 1 strainFlow2D Ψ z₀ = 4 := by
    rw [whiteNoiseMomentOp_apply, hΔ, hadv2]; ring
  have hrep : backwardSDEItoGenerator 1 1 (repairedItoDriftVec 1 strainFlow2D)
      strainFlow2D Ψ z₀ = 4 := by
    rw [itoGenerator_repaired_eq_whiteNoiseMomentOp 1 1 (hv_diff z₀) hΨ_cd2.contDiffAt, hwn]
  have hfderiv_v : fderiv ℝ strainFlow2D z₀ (strainFlow2D z₀) = vec2 1 0 := by
    ext i
    rw [fderiv_self_apply_coord (hv_diff z₀) i, Fin.sum_univ_two]
    fin_cases i
    · have hp0 : partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) z₀ = 1 := by
        simpa using partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 z₀
      have hp1 : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) z₀ = 0 := by
        simpa [PiLp.single_apply] using
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 1 z₀
      simp [strainFlow2D, z₀, hp0, hp1]
    · have hp1_neg : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1) z₀ = -1 := by
        have hneg : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1) =
            fun y ↦ (-1 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y) := by
          ext y; simp
        rw [hneg, partialDeriv_const_smul 1 (-1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 1 z₀]
        simp
      have hp0_neg : partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1) z₀ = 0 := by
        have hneg : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1) =
            fun y ↦ (-1 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y) := by
          ext y; simp
        rw [hneg, partialDeriv_const_smul 0 (-1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 z₀]
        simp
      change strainFlow2D z₀ 0 *
            partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D y 1) z₀ +
          strainFlow2D z₀ 1 *
            partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D y 1) z₀ =
        vec2 1 0 1
      have hsf1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D y 1) =
          fun y ↦ -y 1 := by ext y; simp
      rw [hsf1, hp0_neg, hp1_neg]
      simp [strainFlow2D, z₀]
  have hprint : backwardSDEItoGenerator 1 1 (printedEq7DriftVec 1 strainFlow2D)
      strainFlow2D Ψ z₀ = 5 := by
    rw [itoGenerator_printedEq7_eq_whiteNoiseMomentOp_add 1 1 (hv_diff z₀) hΨ_cd2.contDiffAt,
      hwn, hfderiv_v, EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial, dotProduct, Fin.sum_univ_two, spatialGrad_apply, hpd0, hpd1, z₀]
    norm_num
  exact ⟨spatialDiv_strainFlow2D, contDiff_strainFlow2D, hΨ_cd, hwn, hrep, hprint, by linarith⟩

end Section3Generators

/-! ### $N$-Point Moment Closure and Majda's 2D Linear Shear Equation (Equation (9)) -/

section MajdaLinearShear

/-- $N$-point configuration velocity field $\mathbf{V}_N(\mathbf{x}_1, \dots, \mathbf{x}_N) =
(\mathbf{v}(\mathbf{x}_1), \dots, \mathbf{v}(\mathbf{x}_N))$ flattened into $\mathbb{R}^{N d}$. -/
@[expose] def nPointVelocityField {N d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin (N * d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  flattenConfig fun j ↦ v (unflattenConfig X j)

/-- $N$-point white-noise moment-closure operator on $(\mathbb{R}^d)^N$:
$(M^{(N)}_{\kappa, g, \mathbf{v}} \Psi)(\mathbf{x}_1, \dots, \mathbf{x}_N) =
\kappa \sum_{j=1}^N \Delta_{\mathbf{x}_j} \Psi + \frac{g^2}{2} \bigl(\sum_{j=1}^N \mathbf{v}
(\mathbf{x}_j) \cdot \nabla_{\mathbf{x}_j}\bigr)^2 \Psi$. -/
@[expose] def nPointWhiteNoiseMomentOp (N : ℕ) {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ * nPointSumOp N (fun f ↦ Δ f) Ψ xs +
    (g ^ 2 / 2) * nPointSumOp N (advectionOp v) (nPointSumOp N (advectionOp v) Ψ) xs

@[simp, grind =]
theorem nPointWhiteNoiseMomentOp_apply (N : ℕ) {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    nPointWhiteNoiseMomentOp N κ g v Ψ xs =
      κ * nPointSumOp N (fun f ↦ Δ f) Ψ xs +
        (g ^ 2 / 2) * nPointSumOp N (advectionOp v) (nPointSumOp N (advectionOp v) Ψ) xs := rfl

/-- Advection along `nPointVelocityField v` on the enlarged space $\mathbb{R}^{N d}$ equals the
$N$-point sum of slotwise advections $\sum_{j=1}^N \mathbf{v}(\mathbf{x}_j) \cdot
\nabla_{\mathbf{x}_j}$. -/
theorem advectionOp_nPointVelocityField {N d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {xs : Fin N → EuclideanSpace ℝ (Fin d)} (hΨ : DifferentiableAt ℝ Ψ xs) :
    advectionOp (nPointVelocityField v) (Ψ ∘ unflattenConfig) (flattenConfig xs) =
      nPointSumOp N (advectionOp v) Ψ xs := by
  rw [advectionOp_eq_sum_partialDeriv, ← finProdFinEquiv.sum_comp,
    ← Finset.univ_product_univ, Finset.sum_product, nPointSumOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [slotLiftOp_apply, advectionOp_eq_sum_partialDeriv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_comp_unflattenConfig j i hΨ, slotLiftOp_apply]
  simp [nPointVelocityField]

/-- **Enlarged-space $N$-point White-Noise Moment Closure Bridge**: applying `whiteNoiseMomentOp`
on the enlarged Euclidean space $\mathbb{R}^{N d}$ with `nPointVelocityField v` produces
`nPointWhiteNoiseMomentOp N κ g v` on $(\mathbb{R}^d)^N$ (combining Section 2, Equation (2) with
Section 3, Equation (8)). -/
theorem whiteNoiseMomentOp_comp_unflattenConfig {N d : ℕ} (κ g : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (hv : Differentiable ℝ v) (hΨ : ContDiff ℝ 2 Ψ) :
    whiteNoiseMomentOp κ g (nPointVelocityField v) (Ψ ∘ unflattenConfig) (flattenConfig xs) =
      nPointWhiteNoiseMomentOp N κ g v Ψ xs := by
  rw [whiteNoiseMomentOp_apply, laplacian_comp_unflattenConfig hΨ, nPointWhiteNoiseMomentOp_apply]
  congr 2
  have hadv_eq : advectionOp (nPointVelocityField v) (Ψ ∘ unflattenConfig) =
      (nPointSumOp N (advectionOp v) Ψ) ∘ unflattenConfig := by
    ext X
    simpa [flattenConfig_unflattenConfig] using
      advectionOp_nPointVelocityField v (hΨ.differentiable two_ne_zero (unflattenConfig X))
  have hadv_diff : DifferentiableAt ℝ (nPointSumOp N (advectionOp v) Ψ) xs := by
    have hcomp_cd : ContDiff ℝ 2 (Ψ ∘ unflattenConfig) := hΨ.comp contDiff_unflattenConfig
    have hfn : nPointSumOp N (advectionOp v) Ψ =
        fun zs ↦ ∑ k : Fin (N * d), nPointVelocityField v (flattenConfig zs) k *
          partialDeriv k (Ψ ∘ unflattenConfig) (flattenConfig zs) := by
      ext zs
      rw [← advectionOp_nPointVelocityField v (hΨ.differentiable two_ne_zero zs),
        advectionOp_eq_sum_partialDeriv]
    rw [hfn]
    let flatCLM : (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin (N * d)) :=
      (EuclideanSpace.equiv (Fin (N * d)) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv.symm k).2).comp
            (ContinuousLinearMap.proj (finProdFinEquiv.symm k).1))
    have hflat : flattenConfig (N := N) (d := d) = flatCLM := by ext zs k; rfl
    rw [hflat]
    refine DifferentiableAt.fun_sum (𝕜 := ℝ) (F := ℝ) fun k _ ↦ ?_
    have hvk : DifferentiableAt ℝ (fun zs ↦ nPointVelocityField v (flatCLM zs) k) xs := by
      simp only [nPointVelocityField, flattenConfig_apply]
      have hproj_u : DifferentiableAt ℝ
          (fun zs ↦ unflattenConfig (flatCLM zs) (finProdFinEquiv.symm k).1) xs := by
        have heq : (fun zs ↦ unflattenConfig (flatCLM zs) (finProdFinEquiv.symm k).1) =
            fun zs ↦ zs (finProdFinEquiv.symm k).1 := by
          ext zs l; change unflattenConfig (flattenConfig zs) _ l = _; simp
        rw [heq]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
          (finProdFinEquiv.symm k).1).differentiableAt
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv.symm k).2).differentiableAt.comp _
        ((hv _).comp xs hproj_u))
    have hpk : DifferentiableAt ℝ
        (fun zs ↦ partialDeriv k (Ψ ∘ unflattenConfig) (flatCLM zs)) xs :=
      ((hcomp_cd.partialDeriv (m := 1) le_rfl k).differentiable one_ne_zero _).comp xs
        flatCLM.differentiableAt
    exact hvk.mul hpk
  rw [hadv_eq, advectionOp_nPointVelocityField v hadv_diff]

/-- Enlarged-space PDE equivalence for time-dependent velocity fields $\mathbf{v}(\mathbf{x}, t)$: a
spatially $C^2$ observable $\Psi$ on $(\mathbb{R}^d)^N$ solves the $N$-point white-noise
moment-closure equation with velocity `fun x ↦ v x t` if and only if its flattened representative on
$\mathbb{R}^{N d}$ solves the white-noise moment-closure equation with velocity
`nPointVelocityField (fun x ↦ v x t)`. -/
theorem solvesSpatialEvolution_nPointWhiteNoiseMomentOp_iff {N d : ℕ} (κ g : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → ℝ}
    {Ψ_I : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hv : ∀ t : ℝ, Differentiable ℝ (fun x ↦ v x t))
    (hΨ : ∀ t : ℝ, ContDiff ℝ 2 (fun xs ↦ Ψ xs t)) :
    SolvesSpatialEvolution (fun t ↦ nPointWhiteNoiseMomentOp N κ g (fun x ↦ v x t)) Ψ Ψ_I ↔
    SolvesSpatialEvolution
      (fun t ↦ whiteNoiseMomentOp κ g (nPointVelocityField (fun x ↦ v x t)))
      (fun X t ↦ Ψ (unflattenConfig X) t) (Ψ_I ∘ unflattenConfig) := by
  refine ⟨fun h ↦ ⟨fun X t ↦ h.differentiable_time (unflattenConfig X) t, fun X t ↦ ?_,
      fun X ↦ h.init_eq (unflattenConfig X)⟩,
    fun h ↦ ⟨fun xs t ↦ ?_, fun xs t ↦ ?_, fun xs ↦ ?_⟩⟩
  · have hX := whiteNoiseMomentOp_comp_unflattenConfig (v := fun x ↦ v x t)
      (Ψ := fun ys ↦ Ψ ys t) κ g (unflattenConfig X) (hv t) (hΨ t)
    rw [flattenConfig_unflattenConfig] at hX
    exact (h.evol_eq (unflattenConfig X) t).trans hX.symm
  · have hd := h.differentiable_time (flattenConfig xs) t
    rwa [unflattenConfig_flattenConfig] at hd
  · have he := h.evol_eq (flattenConfig xs) t
    rw [unflattenConfig_flattenConfig] at he
    exact he.trans (whiteNoiseMomentOp_comp_unflattenConfig (v := fun x ↦ v x t)
      (Ψ := fun ys ↦ Ψ ys t) κ g xs (hv t) (hΨ t))
  · simpa only [Function.comp_apply, unflattenConfig_flattenConfig] using
      h.init_eq (flattenConfig xs)

/-- Majda's 2D linear shear velocity field $\mathbf{v}(x, y) = (y, 0)$ (`MomentClosure.tex` line
223). -/
@[expose] def linearShearFlow (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (z 1) 0

@[simp, grind =]
theorem linearShearFlow_zero (z : EuclideanSpace ℝ (Fin 2)) : linearShearFlow z 0 = z 1 := by
  simp [linearShearFlow]

@[simp, grind =]
theorem linearShearFlow_one (z : EuclideanSpace ℝ (Fin 2)) : linearShearFlow z 1 = 0 := by
  simp [linearShearFlow]

private def linearShearMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private lemma linearShearFlow_eq_toEuclideanLin :
    linearShearFlow = fun z ↦ linearShearMatrix.toEuclideanLin z := by
  ext z i; fin_cases i <;>
    (change (linearShearFlow z) _ = (linearShearMatrix.mulVec z.ofLp) _;
     simp [linearShearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

theorem contDiff_linearShearFlow {n : WithTop ℕ∞} : ContDiff ℝ n linearShearFlow := by
  rw [linearShearFlow_eq_toEuclideanLin]
  exact linearShearMatrix.toEuclideanLin.toContinuousLinearMap.contDiff

/-- `linearShearFlow` is divergence-free ($\nabla \cdot \mathbf{v} = 0$) and has identically
vanishing self-advection $(D\mathbf{v}(\mathbf{z}))\mathbf{v}(\mathbf{z}) = 0$, so its Stratonovich
and Itô backward SDEs coincide. -/
theorem spatialDiv_linearShearFlow (z : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv linearShearFlow z = 0 := by
  rw [← trace_gradMatrix, linearShearFlow_eq_toEuclideanLin, gradMatrix_toEuclideanLin]
  simp [linearShearMatrix, Matrix.trace, Fin.sum_univ_two]

theorem fderiv_self_linearShearFlow (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ linearShearFlow z (linearShearFlow z) = 0 := by
  have hv : DifferentiableAt ℝ linearShearFlow z :=
    (contDiff_linearShearFlow (n := ∞)).differentiable (by simp) z
  ext i; fin_cases i
  · change fderiv ℝ linearShearFlow z (linearShearFlow z) 0 = 0
    rw [fderiv_self_apply_coord hv 0, Fin.sum_univ_two]
    have hp0 : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) z = 0 := by
      simpa using partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 z
    have hfun1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ linearShearFlow y 0) = fun y ↦ y 1 := by
      ext y; simp
    rw [hfun1, hp0]; simp
  · change fderiv ℝ linearShearFlow z (linearShearFlow z) 1 = 0
    rw [fderiv_self_apply_coord hv 1, Fin.sum_univ_two]
    have hfun2 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ linearShearFlow y 1) = 0 := by ext y; simp
    rw [hfun2]; simp

theorem repairedItoDriftVec_linearShearFlow (g : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    repairedItoDriftVec g linearShearFlow z = 0 := by
  simp [repairedItoDriftVec_apply, fderiv_self_linearShearFlow]

/-- Majda's $N$-point shear advection operator $\sum_{j=1}^N y_j \partial_{x_j}$
(`MomentClosure.tex` line 223). -/
@[expose] def majdaShearAdvectionOp (N : ℕ)
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin N, zs j 1 * slotLiftOp j (partialDeriv 0) Ψ zs

@[simp, grind =]
theorem majdaShearAdvectionOp_apply (N : ℕ)
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    majdaShearAdvectionOp N Ψ zs =
      ∑ j : Fin N, zs j 1 * slotLiftOp j (partialDeriv 0) Ψ zs := rfl

/-- Majda's $N$-point linear-shear moment-closure operator
$\kappa \sum_{j=1}^N (\partial_{x_j}^2 + \partial_{y_j}^2) \Psi + \frac{g^2}{2}
\bigl(\sum_{j=1}^N y_j \partial_{x_j}\bigr)^2 \Psi$ (Section 3, Equation (9), lines 223–228). -/
@[expose] def majdaShearMomentOp (N : ℕ) (κ g : ℝ)
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  κ * nPointSumOp N (fun f ↦ Δ f) Ψ zs +
    (g ^ 2 / 2) * majdaShearAdvectionOp N (majdaShearAdvectionOp N Ψ) zs

@[simp, grind =]
theorem majdaShearMomentOp_apply (N : ℕ) (κ g : ℝ)
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    majdaShearMomentOp N κ g Ψ zs =
      κ * nPointSumOp N (fun f ↦ Δ f) Ψ zs +
        (g ^ 2 / 2) * majdaShearAdvectionOp N (majdaShearAdvectionOp N Ψ) zs := rfl

theorem nPointSumOp_advectionOp_linearShearFlow (N : ℕ)
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ) :
    nPointSumOp N (advectionOp linearShearFlow) Ψ = majdaShearAdvectionOp N Ψ := by
  ext zs
  rw [nPointSumOp_apply, majdaShearAdvectionOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [slotLiftOp_apply, advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two]
  simp [linearShearFlow, slotLiftOp_apply]

/-- **Specialization of $N$-Point Moment Closure to Majda's Equation (9)**: when the velocity field
is the 2D linear shear flow $\mathbf{v}(x, y) = (y, 0)$, the $N$-point white-noise moment-closure
operator `nPointWhiteNoiseMomentOp N κ g linearShearFlow` coincides identically with
`majdaShearMomentOp N κ g`. -/
theorem nPointWhiteNoiseMomentOp_linearShearFlow_eq_majda (N : ℕ) (κ g : ℝ)
    (Ψ : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    nPointWhiteNoiseMomentOp N κ g linearShearFlow Ψ zs = majdaShearMomentOp N κ g Ψ zs := by
  simp only [nPointWhiteNoiseMomentOp_apply, majdaShearMomentOp_apply,
    nPointSumOp_advectionOp_linearShearFlow]

end MajdaLinearShear

end Papers.arxiv_2202_11223
