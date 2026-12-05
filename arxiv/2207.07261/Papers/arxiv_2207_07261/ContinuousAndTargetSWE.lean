module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Continuous Shallow Water Equations, Equilibria, and Target Quadrature Discretization

Formalizes Sections 2.2–2.3 and 3.1 of `arXiv:2207.07261v1` (`iccfd11-3003.tex`):

1. **Continuous conservation laws and shallow water equations with topography**:
   - Divergence operators `EuclideanSpace.divergence`, `matFieldDiv`, continuous conservation law
     predicate `IsContinuousConsLawSolution`, shallow water fluxes `sweMassFlux`, `sweMomFlux`,
     `sweFlux`, classical SWE PDE predicate `IsContinuousSWESolution`, lake-at-rest equilibrium
     `IsContinuousLakeAtRest` and its PDE invariance (`isContinuousSWESolution_of_isLakeAtRest`),
     flat-bottom reduction to `IsContinuousConsLawSolution`, and the 1D moving-water steady
     equilibrium identity (`movingWater1D_steady_pde`).
2. **Quadrature source discretization and well-balanced target scheme**:
   - Consistent source `sweSourceConsistent`, quadrature source `sweSourceQuadrature`, exactness
     for locally constant height (`sweSourceQuadrature_eq_sweSourceConsistent_of_const`) together
     with a multi-element 1D $P_1$ witness (`sweSourceQuadrature_p1_2elem_witness`), target
     scheme RHS (`sweTargetMassRhs`, `sweTargetMomRhs`), discrete lake-at-rest condition
     `IsDiscreteLakeAtRest`, exact edge characterization (`sweTargetMomRhs_edge_eq_zero_iff`),
     and target well-balancedness (`sweTarget_wellBalanced_of_isDiscreteLakeAtRest`).

## Main declarations

- `Papers.arxiv_2207_07261.matFieldDiv`, `Papers.arxiv_2207_07261.matFieldDiv_apply`,
  `Papers.arxiv_2207_07261.IsContinuousConsLawSolution`,
  `Papers.arxiv_2207_07261.sweMassFlux`, `Papers.arxiv_2207_07261.sweMomFlux`,
  `Papers.arxiv_2207_07261.sweFlux`, `Papers.arxiv_2207_07261.IsContinuousSWESolution`,
  `Papers.arxiv_2207_07261.IsContinuousLakeAtRest`,
  `Papers.arxiv_2207_07261.isContinuousSWESolution_of_isLakeAtRest`,
  `Papers.arxiv_2207_07261.movingWater1D_steady_pde`.
- `Papers.arxiv_2207_07261.sweSourceConsistent`,
  `Papers.arxiv_2207_07261.sweSourceQuadrature`,
  `Papers.arxiv_2207_07261.sweSourceQuadrature_eq_sweSourceConsistent_of_const`,
  `Papers.arxiv_2207_07261.sweSourceQuadrature_p1_2elem_witness`,
  `Papers.arxiv_2207_07261.sweTargetMassRhs`,
  `Papers.arxiv_2207_07261.sweTargetMomRhs`,
  `Papers.arxiv_2207_07261.IsDiscreteLakeAtRest`,
  `Papers.arxiv_2207_07261.sweTargetMomRhs_edge_eq_zero_iff`,
  `Papers.arxiv_2207_07261.sweTarget_wellBalanced_of_isDiscreteLakeAtRest`.

## Source correspondence

- `iccfd11-3003.tex`, Sections 2.1,
  2.2–2.3, and 3.1.

## Formalization notes

None for the declarations in this module.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Continuous Shallow Water Equations with Topography -/

section ContinuousSWE

variable {d : ℕ}

/-- Spatial divergence $\nabla \cdot M(x) = \sum_{k=1}^d \partial_{e_k} (M(x) e_k)$ of a
matrix-valued flux $M : \mathbb{R}^d \to (\mathbb{R}^d \to_\mathbb{R} \mathbb{R}^d)$. -/
def matFieldDiv (M : Euc[d] → Euc[d] →ₗ[ℝ] Euc[d]) (x : Euc[d]) : Euc[d] :=
  ∑ k : Fin d,
    fderiv ℝ (fun y ↦ M y (EuclideanSpace.single k (1 : ℝ))) x (EuclideanSpace.single k (1 : ℝ))

@[grind =]
theorem matFieldDiv_apply (M : Euc[d] → Euc[d] →ₗ[ℝ] Euc[d]) (x : Euc[d]) :
    matFieldDiv M x = ∑ k : Fin d,
      fderiv ℝ (fun y ↦ M y (EuclideanSpace.single k (1 : ℝ))) x
        (EuclideanSpace.single k (1 : ℝ)) := by
  rfl

/-- Classical continuous solution predicate for a conservation law $\partial_t u + \nabla \cdot
\mathbf{f}(u) = 0$ on $\Omega \times T_{\mathrm{int}}$. -/
def IsContinuousConsLawSolution (Ω : Set Euc[d]) (T_int : Set ℝ)
    (f : ℝ × Euc[d] → Euc[d] →ₗ[ℝ] ℝ × Euc[d])
    (h : ℝ → Euc[d] → ℝ) (hv : ℝ → Euc[d] → Euc[d]) : Prop :=
  ∀ t ∈ T_int, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ h τ x) t ∧
    DifferentiableAt ℝ (fun τ ↦ hv τ x) t ∧
    (∀ k : Fin d, DifferentiableAt ℝ (fun y ↦
      f (h t y, hv t y) (EuclideanSpace.single k (1 : ℝ))) x) ∧
    deriv (fun τ ↦ h τ x) t +
      ∑ k : Fin d, (fderiv ℝ (fun y ↦ f (h t y, hv t y) (EuclideanSpace.single k (1 : ℝ))) x
        (EuclideanSpace.single k (1 : ℝ))).1 = 0 ∧
    deriv (fun τ ↦ hv τ x) t +
      ∑ k : Fin d, (fderiv ℝ (fun y ↦ f (h t y, hv t y) (EuclideanSpace.single k (1 : ℝ))) x
        (EuclideanSpace.single k (1 : ℝ))).2 = 0

@[grind =]
theorem isContinuousConsLawSolution_iff {Ω : Set Euc[d]} {T_int : Set ℝ}
    {f : ℝ × Euc[d] → Euc[d] →ₗ[ℝ] ℝ × Euc[d]}
    {h : ℝ → Euc[d] → ℝ} {hv : ℝ → Euc[d] → Euc[d]} :
    IsContinuousConsLawSolution Ω T_int f h hv ↔
      ∀ t ∈ T_int, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ h τ x) t ∧
        DifferentiableAt ℝ (fun τ ↦ hv τ x) t ∧
        (∀ k : Fin d, DifferentiableAt ℝ (fun y ↦
          f (h t y, hv t y) (EuclideanSpace.single k (1 : ℝ))) x) ∧
        deriv (fun τ ↦ h τ x) t +
          ∑ k : Fin d, (fderiv ℝ (fun y ↦ f (h t y, hv t y) (EuclideanSpace.single k (1 : ℝ))) x
            (EuclideanSpace.single k (1 : ℝ))).1 = 0 ∧
        deriv (fun τ ↦ hv τ x) t +
          ∑ k : Fin d, (fderiv ℝ (fun y ↦ f (h t y, hv t y) (EuclideanSpace.single k (1 : ℝ))) x
            (EuclideanSpace.single k (1 : ℝ))).2 = 0 := by
  rfl

/-- Mass flux linear functional $\mathbf{c} \mapsto (h\mathbf{v}) \cdot \mathbf{c}$ of the shallow
water equations. -/
def sweMassFlux (hv : Euc[d]) : Euc[d] →ₗ[ℝ] ℝ :=
  innerₛₗ ℝ hv

@[grind =]
theorem sweMassFlux_apply (hv c : Euc[d]) : sweMassFlux hv c = ⟪hv, c⟫ := by
  rfl

/-- Momentum flux tensor $\mathbf{f}^{h\mathbf{v}}(h, h\mathbf{v}) = h^{-1} (h\mathbf{v}) \otimes
(h\mathbf{v}) + \frac{g}{2} h^2 \mathcal{I}$ acting linearly on $\mathbf{c} \in \mathbb{R}^d$. -/
def sweMomFlux (g h : ℝ) (hv : Euc[d]) : Euc[d] →ₗ[ℝ] Euc[d] where
  toFun c := (h⁻¹ * ⟪hv, c⟫) • hv + (g / 2 * h ^ 2) • c
  map_add' c₁ c₂ := by
    rw [inner_add_right]
    module
  map_smul' r c := by
    rw [real_inner_smul_right, RingHom.id_apply]
    module

@[grind =]
theorem sweMomFlux_apply (g h : ℝ) (hv c : Euc[d]) :
    sweMomFlux g h hv c = (h⁻¹ * ⟪hv, c⟫) • hv + (g / 2 * h ^ 2) • c := by
  rfl

/-- When $h\mathbf{v} = h \mathbf{v}$, the momentum flux equals $h (\mathbf{v} \cdot \mathbf{c})
\mathbf{v} + \frac{g}{2} h^2 \mathbf{c}$ identically for all $h \in \mathbb{R}$ (including
$h = 0$). -/
theorem sweMomFlux_eq_of_eq_smul {g h : ℝ} {hv v : Euc[d]} (hhv : hv = h • v) (c : Euc[d]) :
    sweMomFlux g h hv c = (h * ⟪v, c⟫) • v + (g / 2 * h ^ 2) • c := by
  rw [sweMomFlux_apply, hhv, real_inner_smul_left, smul_smul]
  have hcoef : h⁻¹ * (h * ⟪v, c⟫) * h = h * ⟪v, c⟫ := by
    by_cases hh : h = 0
    · simp [hh]
    · field_simp [hh]
  rw [hcoef]

@[simp]
theorem sweMomFlux_zero_state (g : ℝ) : sweMomFlux (d := d) g 0 0 = 0 := by
  ext c; simp [sweMomFlux_apply]

/-- Combined shallow water flux
$\mathbf{f}(u) = (h\mathbf{v}^\top,\; \mathbf{f}^{h\mathbf{v}})^\top$
on conserved states $u = (h, h\mathbf{v}) \in \mathbb{R} \times \mathbb{R}^d$. -/
def sweFlux (g : ℝ) (u : ℝ × Euc[d]) : Euc[d] →ₗ[ℝ] ℝ × Euc[d] where
  toFun c := (sweMassFlux u.2 c, sweMomFlux g u.1 u.2 c)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

@[grind =]
theorem sweFlux_apply (g : ℝ) (u : ℝ × Euc[d]) (c : Euc[d]) :
    sweFlux g u c = (sweMassFlux u.2 c, sweMomFlux g u.1 u.2 c) := by
  rfl

/-- Classical continuous solution predicate for the shallow water equations with topography:
$\partial_t h + \nabla \cdot (h\mathbf{v}) = 0$ and $\partial_t (h\mathbf{v}) + \nabla \cdot
(h\mathbf{v} \otimes \mathbf{v} + \frac{g}{2}h^2 \mathcal{I}) + g h \nabla b = 0$. -/
def IsContinuousSWESolution (g : ℝ) (Ω : Set Euc[d]) (T_int : Set ℝ) (b : Euc[d] → ℝ)
    (h : ℝ → Euc[d] → ℝ) (v : ℝ → Euc[d] → Euc[d]) : Prop :=
  ∀ t ∈ T_int, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ h τ x) t ∧
    DifferentiableAt ℝ (fun τ ↦ h τ x • v τ x) t ∧
    DifferentiableAt ℝ (fun y ↦ h t y • v t y) x ∧
    (∀ k : Fin d, DifferentiableAt ℝ (fun y ↦
      sweMomFlux g (h t y) (h t y • v t y) (EuclideanSpace.single k (1 : ℝ))) x) ∧
    DifferentiableAt ℝ b x ∧
    deriv (fun τ ↦ h τ x) t + EuclideanSpace.divergence (fun y ↦ h t y • v t y) x = 0 ∧
    deriv (fun τ ↦ h τ x • v τ x) t +
      matFieldDiv (fun y ↦ sweMomFlux g (h t y) (h t y • v t y)) x +
      (g * h t x) • gradient b x = 0

@[grind =]
theorem isContinuousSWESolution_iff {g : ℝ} {Ω : Set Euc[d]} {T_int : Set ℝ} {b : Euc[d] → ℝ}
    {h : ℝ → Euc[d] → ℝ} {v : ℝ → Euc[d] → Euc[d]} :
    IsContinuousSWESolution g Ω T_int b h v ↔
      ∀ t ∈ T_int, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ h τ x) t ∧
        DifferentiableAt ℝ (fun τ ↦ h τ x • v τ x) t ∧
        DifferentiableAt ℝ (fun y ↦ h t y • v t y) x ∧
        (∀ k : Fin d, DifferentiableAt ℝ (fun y ↦
          sweMomFlux g (h t y) (h t y • v t y) (EuclideanSpace.single k (1 : ℝ))) x) ∧
        DifferentiableAt ℝ b x ∧
        deriv (fun τ ↦ h τ x) t + EuclideanSpace.divergence (fun y ↦ h t y • v t y) x = 0 ∧
        deriv (fun τ ↦ h τ x • v τ x) t +
          matFieldDiv (fun y ↦ sweMomFlux g (h t y) (h t y • v t y)) x +
          (g * h t x) • gradient b x = 0 := by
  rfl

/-- Flat-topography compatibility: when $b \equiv \mathrm{const}$ on open $\Omega$, a continuous
SWE solution solves the homogeneous conservation law `IsContinuousConsLawSolution` with flux
`sweFlux g`. -/
theorem isContinuousConsLawSolution_of_swe_const {g b₀ : ℝ} {Ω : Set Euc[d]} (hΩ : IsOpen Ω)
    {T_int : Set ℝ} {b : Euc[d] → ℝ} (hb : ∀ x ∈ Ω, b x = b₀)
    {h : ℝ → Euc[d] → ℝ} {v : ℝ → Euc[d] → Euc[d]}
    (hswe : IsContinuousSWESolution g Ω T_int b h v) :
    IsContinuousConsLawSolution Ω T_int (sweFlux g) h (fun t x ↦ h t x • v t x) := by
  intro t ht x hx
  rcases isContinuousSWESolution_iff.mp hswe t ht x hx with
    ⟨hht, hhvt, hhvx, hmomx, _, hpde1, hpde2⟩
  have hb_loc : b =ᶠ[nhds x] fun _ ↦ b₀ := by
    filter_upwards [hΩ.mem_nhds hx] with y hy using hb y hy
  have hgradb0 : gradient b x = 0 := by
    rw [hb_loc.gradient_eq, gradient_fun_const]
  rw [hgradb0, smul_zero, add_zero] at hpde2
  have hmass_diff : ∀ k : Fin d, DifferentiableAt ℝ
      (fun y ↦ sweMassFlux (h t y • v t y) (EuclideanSpace.single k (1 : ℝ))) x := by
    intro k
    have hfun : (fun y ↦ sweMassFlux (h t y • v t y) (EuclideanSpace.single k (1 : ℝ))) =
        fun y ↦ innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) (h t y • v t y) := by
      funext y
      rw [sweMassFlux_apply, innerSL_apply_apply, real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).differentiableAt.comp x hhvx
  refine ⟨hht, hhvt, fun k ↦ (hmass_diff k).prodMk (hmomx k), ?_, ?_⟩
  · have hf1 : ∀ k : Fin d,
        (fderiv ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) (EuclideanSpace.single k (1 : ℝ))) x
          (EuclideanSpace.single k (1 : ℝ))).1 =
          (fderiv ℝ (fun y ↦ h t y • v t y) x (EuclideanSpace.single k (1 : ℝ))).ofLp k := by
      intro k
      let ek : Euc[d] := EuclideanSpace.single k (1 : ℝ)
      let L₁ : Euc[d] →L[ℝ] ℝ := innerSL ℝ ek
      have hfst : (fun y ↦ (sweFlux g (h t y, h t y • v t y) ek).1) =
          fun y ↦ L₁ (h t y • v t y) := by
        funext y
        rw [sweFlux_apply, sweMassFlux_apply, innerSL_apply_apply, real_inner_comm]
      have hdiff_k : DifferentiableAt ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) ek) x :=
        (hmass_diff k).prodMk (hmomx k)
      have hfd : HasFDerivAt (fun y ↦ (sweFlux g (h t y, h t y • v t y) ek).1)
          ((ContinuousLinearMap.fst ℝ ℝ Euc[d]).comp
            (fderiv ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) ek) x)) x :=
        (ContinuousLinearMap.fst ℝ ℝ Euc[d]).hasFDerivAt.comp x hdiff_k.hasFDerivAt
      have hfd' : HasFDerivAt (fun y ↦ L₁ (h t y • v t y))
          (L₁.comp (fderiv ℝ (fun y ↦ h t y • v t y) x)) x :=
        L₁.hasFDerivAt.comp x hhvx.hasFDerivAt
      rw [hfst] at hfd
      have hu := ContinuousLinearMap.ext_iff.mp (hfd.unique hfd') ek
      change ((fderiv ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) ek) x) ek).1 =
          L₁ ((fderiv ℝ (fun y ↦ h t y • v t y) x) ek) at hu
      rw [hu]
      simp [L₁, ek, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [EuclideanSpace.divergence_def] at hpde1
    simp_rw [EuclideanSpace.coordPartialDeriv_def] at hpde1
    simp_rw [hf1]
    exact hpde1
  · have hf2 : ∀ k : Fin d,
        (fderiv ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) (EuclideanSpace.single k (1 : ℝ))) x
          (EuclideanSpace.single k (1 : ℝ))).2 =
          fderiv ℝ (fun y ↦
              sweMomFlux g (h t y) (h t y • v t y) (EuclideanSpace.single k (1 : ℝ))) x
            (EuclideanSpace.single k (1 : ℝ)) := by
      intro k
      let ek : Euc[d] := EuclideanSpace.single k (1 : ℝ)
      have hdiff_k : DifferentiableAt ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) ek) x :=
        (hmass_diff k).prodMk (hmomx k)
      have hfd : HasFDerivAt (fun y ↦ sweMomFlux g (h t y) (h t y • v t y) ek)
          ((ContinuousLinearMap.snd ℝ ℝ Euc[d]).comp
            (fderiv ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) ek) x)) x :=
        (ContinuousLinearMap.snd ℝ ℝ Euc[d]).hasFDerivAt.comp x hdiff_k.hasFDerivAt
      have hu := ContinuousLinearMap.ext_iff.mp (hfd.unique (hmomx k).hasFDerivAt) ek
      change ((fderiv ℝ (fun y ↦ sweFlux g (h t y, h t y • v t y) ek) x) ek).2 =
          (fderiv ℝ (fun y ↦ sweMomFlux g (h t y) (h t y • v t y) ek) x) ek at hu
      exact hu
    rw [matFieldDiv_apply] at hpde2
    simp_rw [hf2]
    exact hpde2

/-- Continuous lake-at-rest equilibrium predicate:
$\mathbf{v} = \vec{0}$ and $h \nabla(h + b) = 0$ on $\Omega$. -/
def IsContinuousLakeAtRest (Ω : Set Euc[d]) (b h : Euc[d] → ℝ) (v : Euc[d] → Euc[d]) : Prop :=
  (∀ x ∈ Ω, v x = 0) ∧
  DifferentiableOn ℝ h Ω ∧
  DifferentiableOn ℝ b Ω ∧
  ∀ x ∈ Ω, h x • gradient (fun y ↦ h y + b y) x = 0

@[grind =]
theorem isContinuousLakeAtRest_iff {Ω : Set Euc[d]} {b h : Euc[d] → ℝ} {v : Euc[d] → Euc[d]} :
    IsContinuousLakeAtRest Ω b h v ↔
      (∀ x ∈ Ω, v x = 0) ∧
        DifferentiableOn ℝ h Ω ∧
        DifferentiableOn ℝ b Ω ∧
        ∀ x ∈ Ω, h x • gradient (fun y ↦ h y + b y) x = 0 := by
  rfl

private lemma inner_single_gradient {f : Euc[d] → ℝ} {x : Euc[d]} (_hf : DifferentiableAt ℝ f x)
    (k : Fin d) :
    (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) = (gradient f x).ofLp k := by
  have hin : ⟪gradient f x, EuclideanSpace.single k (1 : ℝ)⟫ =
      fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ)) := inner_gradient_left
  simp only [EuclideanSpace.inner_single_right, one_mul] at hin
  exact hin.symm

private lemma sum_fderiv_single_smul {f : Euc[d] → ℝ} {x : Euc[d]} (hf : DifferentiableAt ℝ f x) :
    ∑ k : Fin d, (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) •
        EuclideanSpace.single k (1 : ℝ) =
      gradient f x := by
  have hrepr := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (gradient f x)
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul] at hrepr
  calc
    ∑ k : Fin d, (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) •
        EuclideanSpace.single k (1 : ℝ)
      = ∑ k : Fin d, ((gradient f x).ofLp k) • EuclideanSpace.single k (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_single_gradient hf k]
    _ = gradient f x := hrepr

/-- Every stationary lake-at-rest configuration on an open domain $\Omega$
is a classical solution of the SWE with topography. -/
theorem isContinuousSWESolution_of_isLakeAtRest {g : ℝ} {Ω : Set Euc[d]} (hΩ : IsOpen Ω)
    {T_int : Set ℝ} {b h₀ : Euc[d] → ℝ} {v₀ : Euc[d] → Euc[d]}
    (hLAR : IsContinuousLakeAtRest Ω b h₀ v₀) :
    IsContinuousSWESolution g Ω T_int b (fun _ x ↦ h₀ x) (fun _ x ↦ v₀ x) := by
  rcases hLAR with ⟨hv0, hh_diff, hb_diff, hH⟩
  intro t _ x hx
  have hhd : DifferentiableAt ℝ h₀ x := (hh_diff x hx).differentiableAt (hΩ.mem_nhds hx)
  have hbd : DifferentiableAt ℝ b x := (hb_diff x hx).differentiableAt (hΩ.mem_nhds hx)
  have hv_loc : ∀ᶠ y in nhds x, h₀ y • v₀ y = 0 := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hv0 y hy, smul_zero]
  have hv_eq0 : (fun y ↦ h₀ y • v₀ y) =ᶠ[nhds x] (fun _ ↦ (0 : Euc[d])) := hv_loc
  have hm_eq : ∀ k : Fin d,
      (fun y ↦ sweMomFlux g (h₀ y) (h₀ y • v₀ y) (EuclideanSpace.single k (1 : ℝ))) =ᶠ[nhds x]
      (fun y ↦ (g / 2 * h₀ y ^ 2) • EuclideanSpace.single k (1 : ℝ)) := by
    intro k
    filter_upwards [hv_loc] with y hy
    rw [hy, sweMomFlux_apply, inner_zero_left, mul_zero, zero_smul, zero_add]
  have hsq_diff : DifferentiableAt ℝ (fun y ↦ g / 2 * h₀ y ^ 2) x :=
    (hhd.pow 2).const_mul (g / 2)
  have hm_diff : ∀ k : Fin d,
      DifferentiableAt ℝ (fun y ↦ sweMomFlux g (h₀ y) (h₀ y • v₀ y)
        (EuclideanSpace.single k (1 : ℝ))) x := fun k ↦
    (hsq_diff.smul_const (EuclideanSpace.single k (1 : ℝ))).congr_of_eventuallyEq (hm_eq k)
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_, hm_diff, hbd, ?_, ?_⟩
  · exact (differentiableAt_const (0 : Euc[d])).congr_of_eventuallyEq hv_eq0
  · rw [deriv_const, zero_add, EuclideanSpace.divergence_congr_of_eventuallyEq hv_loc]
    exact EuclideanSpace.divergence_zero x
  · rw [deriv_const, zero_add, matFieldDiv_apply]
    have hgrad_sq : gradient (fun y ↦ g / 2 * h₀ y ^ 2) x = (g * h₀ x) • gradient h₀ x := by
      have hfd : fderiv ℝ (fun y ↦ g / 2 * h₀ y ^ 2) x = (g * h₀ x) • fderiv ℝ h₀ x := by
        have h1 : HasFDerivAt (fun y ↦ h₀ y ^ 2) ((2 * h₀ x) • fderiv ℝ h₀ x) x := by
          simpa [pow_one] using hhd.hasFDerivAt.pow 2
        have h2 : HasFDerivAt (fun y ↦ g / 2 * h₀ y ^ 2)
            ((g / 2) • (2 * h₀ x) • fderiv ℝ h₀ x) x :=
          h1.const_smul (g / 2)
        rw [h2.fderiv, smul_smul]
        congr 1; ring
      apply ext_inner_right ℝ; intro w
      rw [inner_gradient_left, hfd, smul_apply, smul_eq_mul, real_inner_smul_left,
        inner_gradient_left]
    have hterm : ∀ k : Fin d,
        fderiv ℝ (fun y ↦ sweMomFlux g (h₀ y) (h₀ y • v₀ y) (EuclideanSpace.single k (1 : ℝ))) x
            (EuclideanSpace.single k (1 : ℝ)) =
          (fderiv ℝ (fun y ↦ g / 2 * h₀ y ^ 2) x (EuclideanSpace.single k (1 : ℝ))) •
            EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
      rw [(hm_eq k).fderiv_eq, (hsq_diff.hasFDerivAt.smul_const
        (EuclideanSpace.single k (1 : ℝ))).fderiv]
      rfl
    simp_rw [hterm, sum_fderiv_single_smul hsq_diff, hgrad_sq]
    have hgrad_add : gradient (fun y ↦ h₀ y + b y) x = gradient h₀ x + gradient b x := by
      apply ext_inner_right ℝ; intro w
      have hsum : HasFDerivAt (fun y ↦ h₀ y + b y) (fderiv ℝ h₀ x + fderiv ℝ b x) x :=
        hhd.hasFDerivAt.add hbd.hasFDerivAt
      simp [inner_gradient_left, inner_add_left, hsum.fderiv]
    have hH' := hH x hx
    rw [hgrad_add, smul_add] at hH'
    calc
      (g * h₀ x) • gradient h₀ x + (g * h₀ x) • gradient b x
        = g • (h₀ x • gradient h₀ x + h₀ x • gradient b x) := by module
      _ = g • (0 : Euc[d]) := by rw [hH']
      _ = 0 := smul_zero g

/-- **1D Moving-water steady equilibrium**: on an open domain $\Omega \subseteq \mathbb{R}^1$, any
time-independent smooth configuration $(h, v)$ with constant discharge $hv$ and constant Bernoulli
head $\frac{1}{2} v^2 + g(h + b)$ solves the continuous SWE PDE. -/
theorem movingWater1D_steady_pde {g C₁ C₂ : ℝ} {Ω : Set (Euc[1])} (hΩ : IsOpen Ω)
    {T_int : Set ℝ} {b h₀ v₀ : Euc[1] → ℝ}
    (hh : DifferentiableOn ℝ h₀ Ω) (hv : DifferentiableOn ℝ v₀ Ω)
    (hb : DifferentiableOn ℝ b Ω)
    (h_q : ∀ x ∈ Ω, h₀ x * v₀ x = C₁)
    (h_bern : ∀ x ∈ Ω, (1 / 2 : ℝ) * v₀ x ^ 2 + g * (h₀ x + b x) = C₂) :
    IsContinuousSWESolution g Ω T_int b (fun _ x ↦ h₀ x)
      (fun _ x ↦ v₀ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  intro t _ x hx
  have hhd : DifferentiableAt ℝ h₀ x := (hh x hx).differentiableAt (hΩ.mem_nhds hx)
  have hvd : DifferentiableAt ℝ v₀ x := (hv x hx).differentiableAt (hΩ.mem_nhds hx)
  have hbd : DifferentiableAt ℝ b x := (hb x hx).differentiableAt (hΩ.mem_nhds hx)
  have hq_loc : (fun y ↦ h₀ y * v₀ y) =ᶠ[nhds x] fun _ ↦ C₁ := by
    filter_upwards [hΩ.mem_nhds hx] with y hy using h_q y hy
  have hb_loc : (fun y ↦ (1 / 2 : ℝ) * v₀ y ^ 2 + g * (h₀ y + b y)) =ᶠ[nhds x] fun _ ↦ C₂ := by
    filter_upwards [hΩ.mem_nhds hx] with y hy using h_bern y hy
  have hq_deriv : fderiv ℝ (fun y ↦ h₀ y * v₀ y) x e₀ = 0 := by
    rw [hq_loc.fderiv_eq, fderiv_const_apply]; rfl
  have hb_deriv : fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * v₀ y ^ 2 + g * (h₀ y + b y)) x e₀ = 0 := by
    rw [hb_loc.fderiv_eq, fderiv_const_apply]; rfl
  have h_bern_rule : fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * v₀ y ^ 2 + g * (h₀ y + b y)) x e₀ =
      v₀ x * fderiv ℝ v₀ x e₀ + g * (fderiv ℝ h₀ x e₀ + fderiv ℝ b x e₀) := by
    have hv2 : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * v₀ y ^ 2) ((v₀ x) • fderiv ℝ v₀ x) x := by
      have h2 : HasFDerivAt (fun y ↦ v₀ y ^ 2) ((2 * v₀ x) • fderiv ℝ v₀ x) x := by
        simpa [pow_one] using hvd.hasFDerivAt.pow 2
      convert h2.const_smul (1 / 2 : ℝ) using 1
      ext w; simp; ring
    have hg_hb : HasFDerivAt (fun y ↦ g * (h₀ y + b y))
        (g • (fderiv ℝ h₀ x + fderiv ℝ b x)) x :=
      (hhd.hasFDerivAt.add hbd.hasFDerivAt).const_smul g
    have hsum_fd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * v₀ y ^ 2 + g * (h₀ y + b y))
        ((v₀ x) • fderiv ℝ v₀ x + g • (fderiv ℝ h₀ x + fderiv ℝ b x)) x := hv2.add hg_hb
    rw [hsum_fd.fderiv]
    change ((v₀ x) • fderiv ℝ v₀ x) e₀ + (g • (fderiv ℝ h₀ x + fderiv ℝ b x)) e₀ = _
    simp only [smul_apply, add_apply, smul_eq_mul]
  have hv_fun : (fun y ↦ h₀ y • (v₀ y • e₀)) = fun y ↦ (h₀ y * v₀ y) • e₀ := by
    ext y k; simp [mul_assoc]
  have hm_fun : (fun y ↦ sweMomFlux g (h₀ y) (h₀ y • (v₀ y • e₀)) e₀) =
      fun y ↦ ((h₀ y * v₀ y) * v₀ y + g / 2 * h₀ y ^ 2) • e₀ := by
    funext y
    rw [sweMomFlux_eq_of_eq_smul (v := v₀ y • e₀) rfl e₀, real_inner_smul_left, he₀_norm, mul_one,
      smul_smul, ← add_smul]
  have hflux_diff : DifferentiableAt ℝ (fun y ↦ (h₀ y * v₀ y) * v₀ y + g / 2 * h₀ y ^ 2) x :=
    ((hhd.mul hvd).mul hvd).add ((hhd.pow 2).const_mul (g / 2))
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_, ?_, hbd, ?_, ?_⟩
  · rw [hv_fun]
    exact (hhd.mul hvd).smul_const e₀
  · intro k
    fin_cases k
    change DifferentiableAt ℝ (fun y ↦ sweMomFlux g (h₀ y) (h₀ y • (v₀ y • e₀)) e₀) x
    rw [hm_fun]
    exact hflux_diff.smul_const e₀
  · rw [deriv_const, zero_add, EuclideanSpace.divergence_def, Fin.sum_univ_one,
      EuclideanSpace.coordPartialDeriv_def]
    change (fderiv ℝ (fun y ↦ h₀ y • (v₀ y • e₀)) x e₀).ofLp 0 = 0
    have hsm_fd : HasFDerivAt (fun y ↦ (h₀ y * v₀ y) • e₀)
        ((fderiv ℝ (fun y ↦ h₀ y * v₀ y) x).smulRight e₀) x :=
      (hhd.mul hvd).hasFDerivAt.smul_const e₀
    rw [hv_fun, hsm_fd.fderiv]
    simp [hq_deriv]
  · rw [deriv_const, zero_add, matFieldDiv_apply, Fin.sum_univ_one]
    change fderiv ℝ (fun y ↦ sweMomFlux g (h₀ y) (h₀ y • (v₀ y • e₀)) e₀) x e₀ +
      (g * h₀ x) • gradient b x = 0
    have hflux_sm : HasFDerivAt (fun y ↦ ((h₀ y * v₀ y) * v₀ y + g / 2 * h₀ y ^ 2) • e₀)
        ((fderiv ℝ (fun y ↦ (h₀ y * v₀ y) * v₀ y + g / 2 * h₀ y ^ 2) x).smulRight e₀) x :=
      hflux_diff.hasFDerivAt.smul_const e₀
    rw [hm_fun, hflux_sm.fderiv]
    have hgrad_b : gradient b x = (fderiv ℝ b x e₀) • e₀ := by
      rw [← sum_fderiv_single_smul hbd, Fin.sum_univ_one]
    have hflux_val : fderiv ℝ (fun y ↦ (h₀ y * v₀ y) * v₀ y + g / 2 * h₀ y ^ 2) x e₀ =
        (h₀ x * v₀ x) * fderiv ℝ v₀ x e₀ + v₀ x * fderiv ℝ (fun y ↦ h₀ y * v₀ y) x e₀ +
          g * h₀ x * fderiv ℝ h₀ x e₀ := by
      have h1 : HasFDerivAt (fun y ↦ (h₀ y * v₀ y) * v₀ y)
          ((h₀ x * v₀ x) • fderiv ℝ v₀ x + (v₀ x) • fderiv ℝ (fun y ↦ h₀ y * v₀ y) x) x :=
        (hhd.mul hvd).hasFDerivAt.mul hvd.hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ g / 2 * h₀ y ^ 2) ((g * h₀ x) • fderiv ℝ h₀ x) x := by
        have hsq : HasFDerivAt (fun y ↦ h₀ y ^ 2) ((2 * h₀ x) • fderiv ℝ h₀ x) x := by
          simpa [pow_one] using hhd.hasFDerivAt.pow 2
        convert hsq.const_smul (g / 2) using 1; ext w; simp; ring
      have hadd_fd : HasFDerivAt (fun y ↦ (h₀ y * v₀ y) * v₀ y + g / 2 * h₀ y ^ 2)
          (((h₀ x * v₀ x) • fderiv ℝ v₀ x + (v₀ x) • fderiv ℝ (fun y ↦ h₀ y * v₀ y) x) +
            (g * h₀ x) • fderiv ℝ h₀ x) x := h1.add h2
      rw [hadd_fd.fderiv]
      change (((h₀ x * v₀ x) • fderiv ℝ v₀ x + (v₀ x) • fderiv ℝ (fun y ↦ h₀ y * v₀ y) x) +
          (g * h₀ x) • fderiv ℝ h₀ x) e₀ = _
      simp only [add_apply, smul_apply, smul_eq_mul]
    change ((fderiv ℝ (fun y ↦ (h₀ y * v₀ y) * v₀ y + g / 2 * h₀ y ^ 2) x e₀) • e₀) +
        (g * h₀ x) • gradient b x = 0
    rw [hgrad_b, smul_smul, ← add_smul, hflux_val, hq_deriv, mul_zero, add_zero]
    have hkey : h₀ x * v₀ x * fderiv ℝ v₀ x e₀ + g * h₀ x * fderiv ℝ h₀ x e₀ +
        g * h₀ x * fderiv ℝ b x e₀ =
        h₀ x * (v₀ x * fderiv ℝ v₀ x e₀ + g * (fderiv ℝ h₀ x e₀ + fderiv ℝ b x e₀)) := by
      ring
    rw [hkey, ← h_bern_rule, hb_deriv, mul_zero, zero_smul]

end ContinuousSWE

/-! ### 2. Target Quadrature Discretization and Well-Balancedness -/

section TargetSchemeAndWellBalancedness

variable {ι : Type*} {d : ℕ}

/-- Consistent Galerkin topography source term
$g \sum_{k \in \mathcal{N}_i} h_k \int_\Omega \varphi_i \varphi_k \nabla b\,\mathrm{d}x$. -/
def sweSourceConsistent (g : ℝ) (stencil : ι → Finset ι) (Ω : Set Euc[d])
    (φ : ι → Euc[d] → ℝ) (b : Euc[d] → ℝ) (h : ι → ℝ) (i : ι) : Euc[d] :=
  g • ∑ k ∈ stencil i, h k • ∫ x in Ω, (φ i x * φ k x) • gradient b x

/-- Quadrature-based topography source term
$g \sum_{j \in \mathcal{N}_i \setminus \{i\}} \frac{h_i + h_j}{2}(b_j - b_i)\,\mathbf{c}_{ij}$. -/
def sweSourceQuadrature [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (i : ι) : Euc[d] :=
  g • ∑ j ∈ (stencil i).erase i, ((h i + h j) / 2 * (b j - b i)) • c i j

/-- Exactness of the source quadrature (`\label{eq-source-quad}` vs `\label{eq-source-cons}`) when
$h_k \equiv h_0$ on $\mathcal{N}_i$ and $b_h = \sum_{j \in S} b_j \varphi_j$ on a partition of
unity $\{\varphi_k\}_{k \in S}$ with $\varphi_i \varphi_k = 0$ off $\mathcal{N}_i$,
$\mathbf{c}_{ij} = \int_\Omega \varphi_i \nabla \varphi_j\,\mathrm{d}x$, and $\{\varphi_k\}$
differentiable on an open full-measure subset $U \subseteq \Omega$. -/
theorem sweSourceQuadrature_eq_sweSourceConsistent_of_const [DecidableEq ι]
    (g h₀ : ℝ) (stencil : ι → Finset ι) (S : Finset ι) {Ω : Set Euc[d]} (hΩ : IsOpen Ω)
    (φ : ι → Euc[d] → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (i : ι)
    (hi : i ∈ stencil i) (hsub : stencil i ⊆ S)
    (h_const : ∀ k ∈ stencil i, h k = h₀)
    (h_supp : ∀ k ∈ S, k ∉ stencil i → ∀ x ∈ Ω, φ i x * φ k x = 0)
    (h_pou : ∀ x ∈ Ω, ∑ k ∈ S, φ k x = 1)
    (U : Set Euc[d]) (hU_open : IsOpen U) (hU_sub : U ⊆ Ω) (hU_ae : volume (Ω \ U) = 0)
    (h_grad : ∀ k ∈ S, ∀ x ∈ U, DifferentiableAt ℝ (φ k) x)
    (h_int_part : ∀ k ∈ S, IntegrableOn (fun x ↦ (φ i x * φ k x) •
      gradient (fun y ↦ ∑ j ∈ S, b j * φ j y) x) Ω volume)
    (h_int_c : ∀ j ∈ S, IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) Ω volume)
    (hc_eq : ∀ j ∈ S, c i j = ∫ x in Ω, φ i x • gradient (φ j) x)
    (hc_zero : ∀ j ∈ S, j ∉ stencil i → c i j = 0) :
    sweSourceQuadrature g stencil c h b i =
      sweSourceConsistent g stencil Ω φ (fun y ↦ ∑ j ∈ S, b j * φ j y) h i := by
  let b_h : Euc[d] → ℝ := fun y ↦ ∑ j ∈ S, b j * φ j y
  have hbh_sum : b_h = ∑ j ∈ S, b j • φ j := by funext y; simp [b_h]
  have hsum_phi : (fun y ↦ ∑ j ∈ S, φ j y) = ∑ j ∈ S, φ j := by funext y; simp
  have hΩU : volume.restrict Ω = volume.restrict U := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    exact ⟨hU_ae, by simp [Set.sdiff_eq_empty.mpr hU_sub]⟩
  have h_int_c_U : ∀ j ∈ S, IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) U volume :=
    fun j hj ↦ by rw [IntegrableOn, ← hΩU]; exact h_int_c j hj
  have hc_eq_U : ∀ j ∈ S, c i j = ∫ x in U, φ i x • gradient (φ j) x :=
    fun j hj ↦ by rw [hc_eq j hj, hΩU]
  have hgrad_bh : ∀ x ∈ U,
      gradient b_h x = ∑ j ∈ S, b j • gradient (φ j) x := fun x hx ↦ by
    apply ext_inner_right ℝ; intro w
    have hfd_sum : HasFDerivAt b_h (∑ j ∈ S, b j • fderiv ℝ (φ j) x) x := by
      rw [hbh_sum]
      exact HasFDerivAt.sum fun j hj ↦ (h_grad j hj x hx).hasFDerivAt.const_smul (b j)
    rw [inner_gradient_left, hfd_sum.fderiv]
    change (∑ j ∈ S, b j • fderiv ℝ (φ j) x) w = _
    rw [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]
  have h_sum_c : ∑ j ∈ S, c i j = 0 := by
    have hzero_fun : ∀ x ∈ U, ∑ j ∈ S, φ i x • gradient (φ j) x = 0 := fun x hx ↦ by
      rw [← Finset.smul_sum]
      have hsum_fd : ∑ j ∈ S, fderiv ℝ (φ j) x = 0 := by
        have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ S, φ j y) (∑ j ∈ S, fderiv ℝ (φ j) x) x := by
          rw [hsum_phi]
          exact HasFDerivAt.sum fun j hj ↦ (h_grad j hj x hx).hasFDerivAt
        have heq_on : (fun y ↦ ∑ j ∈ S, φ j y) =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hU_open.mem_nhds hx] with y hy using h_pou y (hU_sub hy)
        have h2 : HasFDerivAt (fun _ : Euc[d] ↦ (1 : ℝ)) (0 : Euc[d] →L[ℝ] ℝ) x :=
          hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x
        exact h1.unique (h2.congr_of_eventuallyEq heq_on)
      have hsum_g : ∑ j ∈ S, gradient (φ j) x = 0 := by
        apply ext_inner_right ℝ; intro w
        rw [sum_inner, inner_zero_left]
        calc
          ∑ j ∈ S, ⟪gradient (φ j) x, w⟫ = ∑ j ∈ S, fderiv ℝ (φ j) x w := by
            refine Finset.sum_congr rfl fun j _ ↦ inner_gradient_left
          _ = (∑ j ∈ S, fderiv ℝ (φ j) x) w := by rw [sum_apply]
          _ = 0 := by rw [hsum_fd]; rfl
      rw [hsum_g, smul_zero]
    calc
      ∑ j ∈ S, c i j = ∑ j ∈ S, ∫ x in U, φ i x • gradient (φ j) x :=
        Finset.sum_congr rfl fun j hj ↦ hc_eq_U j hj
      _ = ∫ x in U, ∑ j ∈ S, φ i x • gradient (φ j) x := (integral_finsetSum S h_int_c_U).symm
      _ = ∫ x in U, (0 : Euc[d]) := setIntegral_congr_fun hU_open.measurableSet hzero_fun
      _ = 0 := integral_zero _ _
  have hlhs : sweSourceQuadrature g stencil c h b i =
      (g * h₀) • ∑ j ∈ S, b j • c i j := by
    unfold sweSourceQuadrature
    have hconst_sum :
        ∑ j ∈ (stencil i).erase i, ((h i + h j) / 2 * (b j - b i)) • c i j =
          h₀ • ∑ j ∈ (stencil i).erase i, (b j - b i) • c i j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_st : j ∈ stencil i := Finset.mem_of_mem_erase hj
      rw [h_const i hi, h_const j hj_st, smul_smul]
      congr 1; ring
    have herase_eq : ∑ j ∈ (stencil i).erase i, (b j - b i) • c i j =
        ∑ j ∈ stencil i, (b j - b i) • c i j := by
      rw [← Finset.add_sum_erase (stencil i) (fun j ↦ (b j - b i) • c i j) hi]
      simp
    have hsub_eq : ∑ j ∈ stencil i, (b j - b i) • c i j = ∑ j ∈ S, (b j - b i) • c i j :=
      Finset.sum_subset hsub fun j hjS hjnot ↦ by rw [hc_zero j hjS hjnot, smul_zero]
    have hdiff_eq : ∑ j ∈ S, (b j - b i) • c i j = ∑ j ∈ S, b j • c i j := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h_sum_c, smul_zero, sub_zero]
    rw [hconst_sum, herase_eq, hsub_eq, hdiff_eq, smul_smul]
  have hrhs : sweSourceConsistent g stencil Ω φ b_h h i =
      (g * h₀) • ∑ j ∈ S, b j • c i j := by
    unfold sweSourceConsistent
    have hconst_k :
        ∑ k ∈ stencil i, h k • ∫ x in Ω, (φ i x * φ k x) • gradient b_h x =
          h₀ • ∑ k ∈ stencil i, ∫ x in Ω, (φ i x * φ k x) • gradient b_h x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h_const k hk]
    have hsub_k :
        ∑ k ∈ stencil i, ∫ x in Ω, (φ i x * φ k x) • gradient b_h x =
          ∑ k ∈ S, ∫ x in Ω, (φ i x * φ k x) • gradient b_h x := by
      refine Finset.sum_subset hsub fun k hkS hk_not ↦ ?_
      have hz : ∫ x in Ω, (φ i x * φ k x) • gradient b_h x = ∫ x in Ω, (0 : Euc[d]) :=
        setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
          rw [h_supp k hkS hk_not x hx, zero_smul]
      simpa using hz
    have hsum_k :
        ∑ k ∈ S, ∫ x in Ω, (φ i x * φ k x) • gradient b_h x =
          ∫ x in Ω, ∑ k ∈ S, (φ i x * φ k x) • gradient b_h x :=
      (integral_finsetSum S h_int_part).symm
    have hcol : ∫ x in U, ∑ k ∈ S, (φ i x * φ k x) • gradient b_h x =
        ∫ x in U, φ i x • gradient b_h x := by
      refine setIntegral_congr_fun hU_open.measurableSet fun x hx ↦ ?_
      have hterm : ∑ k ∈ S, (φ i x * φ k x) • gradient b_h x =
          ∑ k ∈ S, φ k x • (φ i x • gradient b_h x) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, mul_comm (φ i x) (φ k x), ← smul_smul]
      rw [hterm, ← Finset.sum_smul, h_pou x (hU_sub hx), one_smul]
    have hbh_int : ∫ x in U, φ i x • gradient b_h x =
        ∑ j ∈ S, b j • ∫ x in U, φ i x • gradient (φ j) x := by
      have hint_b : ∀ j ∈ S, IntegrableOn (fun x ↦ b j • (φ i x • gradient (φ j) x)) U volume :=
        fun j hj ↦ (h_int_c_U j hj).smul (b j)
      calc
        ∫ x in U, φ i x • gradient b_h x
          = ∫ x in U, ∑ j ∈ S, b j • (φ i x • gradient (φ j) x) := by
            refine setIntegral_congr_fun hU_open.measurableSet fun x hx ↦ ?_
            rw [hgrad_bh x hx, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ smul_comm (φ i x) (b j) (gradient (φ j) x)
        _ = ∑ j ∈ S, ∫ x in U, b j • (φ i x • gradient (φ j) x) := integral_finsetSum S hint_b
        _ = ∑ j ∈ S, b j • ∫ x in U, φ i x • gradient (φ j) x := by
            refine Finset.sum_congr rfl fun j _ ↦ integral_smul (b j) _
    have hc_sum : ∑ j ∈ S, b j • ∫ x in U, φ i x • gradient (φ j) x =
        ∑ j ∈ S, b j • c i j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hc_eq_U j hj]
    rw [hconst_k, hsub_k, hsum_k, hΩU, hcol, hbh_int, hc_sum, smul_smul]
  exact hlhs.trans hrhs.symm

/-- Concrete multi-element 1D $P_1$ witness on $\Omega = (0, 2)$ with two elements
$U = (0, 1) \cup (1, 2)$, three hat basis functions $\varphi_0, \varphi_1, \varphi_2$ where
$\varphi_1$ has a non-differentiable corner at $x_0 = 1$, non-constant bathymetry $b$, and exact
agreement between `sweSourceQuadrature` and `sweSourceConsistent`. -/
theorem sweSourceQuadrature_p1_2elem_witness :
    let Ω : Set Euc[1] := {x | x.ofLp 0 ∈ Set.Ioo 0 2}
    let U : Set Euc[1] := {x | x.ofLp 0 ∈ Set.Ioo 0 1 ∪ Set.Ioo 1 2}
    let φ : Fin 3 → Euc[1] → ℝ := fun k x ↦
      match k with
      | 0 => max 0 (1 - x.ofLp 0)
      | 1 => max 0 (1 - |x.ofLp 0 - 1|)
      | 2 => max 0 (x.ofLp 0 - 1)
    let stencil : Fin 3 → Finset (Fin 3) := fun k ↦
      match k with
      | 0 => {0, 1}
      | 1 => {0, 1, 2}
      | 2 => {1, 2}
    let c : Fin 3 → Fin 3 → Euc[1] := fun i j ↦ ∫ x in Ω, φ i x • gradient (φ j) x
    let b : Fin 3 → ℝ := ![0, 1, 3]
    let h : Fin 3 → ℝ := fun _ ↦ 2
    IsOpen U ∧ U ⊆ Ω ∧ volume (Ω \ U) = 0 ∧
      ¬ DifferentiableAt ℝ (φ 1) (EuclideanSpace.single (0 : Fin 1) 1) ∧
      b 0 ≠ b 1 ∧
      sweSourceQuadrature 9.81 stencil c h b 1 ≠ 0 ∧
      ∀ i : Fin 3, sweSourceQuadrature 9.81 stencil c h b i =
        sweSourceConsistent 9.81 stencil Ω φ
          (fun y ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)), b j * φ j y) h i := by
  intro Ω U φ stencil c b h
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let Ω₁ : Set Euc[1] := {x | x.ofLp 0 ∈ Set.Ioo 0 1}
  let Ω₂ : Set Euc[1] := {x | x.ofLp 0 ∈ Set.Ioo 1 2}
  have hΩ₁_open : IsOpen Ω₁ := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hΩ₂_open : IsOpen Ω₂ := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hU_eq : U = Ω₁ ∪ Ω₂ := by ext x; simp [U, Ω₁, Ω₂]
  have hU_open : IsOpen U := hU_eq ▸ hΩ₁_open.union hΩ₂_open
  have hU_sub : U ⊆ Ω := fun x hx ↦ by
    rcases hx with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hΩ_diff_U : Ω \ U = {e₀} := by
    ext x
    simp only [Ω, U, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union,
      not_or, not_and, not_lt, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h2⟩, h1_ge, h1_le⟩
      have hx1 : x.ofLp 0 = 1 := by
        by_cases hlt : x.ofLp 0 < 1
        · exact absurd (h1_ge h0) (not_le.mpr hlt)
        · have hge : 1 ≤ x.ofLp 0 := not_lt.mp hlt
          by_cases hgt : 1 < x.ofLp 0
          · exact absurd (h1_le hgt) (not_le.mpr h2)
          · exact le_antisymm (not_lt.mp hgt) hge
      ext k; fin_cases k; simp [e₀, hx1]
    · rintro rfl
      simp [e₀]
  have hU_ae : volume (Ω \ U) = 0 := by rw [hΩ_diff_U, measure_singleton]
  have hΩU : volume.restrict Ω = volume.restrict U := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    exact ⟨hU_ae, by simp [Set.sdiff_eq_empty.mpr hU_sub]⟩
  have hnot_diff : ¬ DifferentiableAt ℝ (φ 1) e₀ := by
    intro hd
    let γ : ℝ → Euc[1] := fun t ↦ (1 + t) • e₀
    have hγ_coord (t : ℝ) : (γ t).ofLp 0 = 1 + t := by simp [γ, e₀]
    have hγ0 : γ 0 = e₀ := by simp [γ]
    have hγ : HasDerivAt γ e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const e₀
    have hfd_γ : HasFDerivAt (φ 1) (fderiv ℝ (φ 1) e₀) (γ 0) := by
      simpa [hγ0] using hd.hasFDerivAt
    have hg : HasDerivAt (φ 1 ∘ γ) (fderiv ℝ (φ 1) e₀ e₀) 0 :=
      hfd_γ.comp_hasDerivAt 0 hγ
    have hpos_nhds : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      rw [← Set.Ioi_inter_Iio]
      exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hneg_nhds : Set.Ioo (-1 : ℝ) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
        self_mem_nhdsWithin
    have hg_pos : HasDerivWithinAt (φ 1 ∘ γ) (-1) (Set.Ioi 0) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (0 - 1) (Set.Ioi 0) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).hasDerivWithinAt
      have hlin' : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Ioi 0) 0 := by
        simpa only [zero_sub] using hlin
      refine hlin'.congr_of_eventuallyEq ?_ (by simp [φ, γ, e₀])
      filter_upwards [hpos_nhds] with t ht
      dsimp only [Function.comp_def, φ]
      rw [hγ_coord, add_sub_cancel_left, abs_of_pos ht.1]
      exact max_eq_right (by linarith [ht.2])
    have hg_neg : HasDerivWithinAt (φ 1 ∘ γ) 1 (Set.Iio 0) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) (0 + 1) (Set.Iio 0) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).hasDerivWithinAt
      have hlin' : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Set.Iio 0) 0 := by
        simpa only [zero_add] using hlin
      refine hlin'.congr_of_eventuallyEq ?_ (by simp [φ, γ, e₀])
      filter_upwards [hneg_nhds] with t ht
      dsimp only [Function.comp_def, φ]
      rw [hγ_coord, add_sub_cancel_left, abs_of_neg ht.2]
      exact (max_eq_right (by linarith [ht.1])).trans (sub_neg_eq_add 1 t)
    have hd_pos : fderiv ℝ (φ 1) e₀ e₀ = -1 :=
      (hg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (hg_pos.derivWithin (uniqueDiffWithinAt_Ioi 0))
    have hd_neg : fderiv ℝ (φ 1) e₀ e₀ = 1 :=
      (hg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
        (hg_neg.derivWithin (uniqueDiffWithinAt_Iio 0))
    linarith
  have haff_fd (a s : ℝ) (x : Euc[1]) :
      HasFDerivAt (fun y : Euc[1] ↦ a + s * y.ofLp 0)
        (s • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    have h1 : HasFDerivAt (fun y : Euc[1] ↦ y.ofLp 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert (hasFDerivAt_const a x).add (h1.const_smul s) using 1
    simp
  have haff_grad (a s : ℝ) (x : Euc[1]) :
      gradient (fun y : Euc[1] ↦ a + s * y.ofLp 0) x = s • e₀ := by
    apply ext_inner_right ℝ; intro w
    rw [inner_gradient_left, (haff_fd a s x).fderiv, smul_apply, smul_eq_mul,
      real_inner_smul_left]
    change s * w.ofLp 0 = s * ⟪e₀, w⟫
    rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  have heq_0_1 : ∀ x ∈ Ω₁, φ 0 =ᶠ[nhds x] fun y : Euc[1] ↦ 1 + (-1) * y.ofLp 0 := fun x hx ↦ by
    filter_upwards [hΩ₁_open.mem_nhds hx] with y hy
    dsimp only [φ]
    rw [max_eq_right (by linarith [hy.2])]
    ring
  have heq_1_1 : ∀ x ∈ Ω₁, φ 1 =ᶠ[nhds x] fun y : Euc[1] ↦ 0 + 1 * y.ofLp 0 := fun x hx ↦ by
    filter_upwards [hΩ₁_open.mem_nhds hx] with y hy
    dsimp only [φ]
    rw [abs_of_neg (by linarith [hy.2]), max_eq_right (by linarith [hy.1])]
    ring
  have heq_2_1 : ∀ x ∈ Ω₁, φ 2 =ᶠ[nhds x] fun y : Euc[1] ↦ 0 + 0 * y.ofLp 0 := fun x hx ↦ by
    filter_upwards [hΩ₁_open.mem_nhds hx] with y hy
    dsimp only [φ]
    rw [max_eq_left (by linarith [hy.2])]
    ring
  have heq_0_2 : ∀ x ∈ Ω₂, φ 0 =ᶠ[nhds x] fun y : Euc[1] ↦ 0 + 0 * y.ofLp 0 := fun x hx ↦ by
    filter_upwards [hΩ₂_open.mem_nhds hx] with y hy
    dsimp only [φ]
    rw [max_eq_left (by linarith [hy.1])]
    ring
  have heq_1_2 : ∀ x ∈ Ω₂, φ 1 =ᶠ[nhds x] fun y : Euc[1] ↦ 2 + (-1) * y.ofLp 0 := fun x hx ↦ by
    filter_upwards [hΩ₂_open.mem_nhds hx] with y hy
    dsimp only [φ]
    rw [abs_of_pos (by linarith [hy.1]), max_eq_right (by linarith [hy.2])]
    ring
  have heq_2_2 : ∀ x ∈ Ω₂, φ 2 =ᶠ[nhds x] fun y : Euc[1] ↦ (-1) + 1 * y.ofLp 0 := fun x hx ↦ by
    filter_upwards [hΩ₂_open.mem_nhds hx] with y hy
    dsimp only [φ]
    rw [max_eq_right (by linarith [hy.1])]
    ring
  have h_grad : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ∀ x ∈ U, DifferentiableAt ℝ (φ k) x := by
    intro k _ x hx
    rcases hx with hx1 | hx2
    · fin_cases k
      · exact (haff_fd 1 (-1) x).differentiableAt.congr_of_eventuallyEq (heq_0_1 x hx1)
      · exact (haff_fd 0 1 x).differentiableAt.congr_of_eventuallyEq (heq_1_1 x hx1)
      · exact (haff_fd 0 0 x).differentiableAt.congr_of_eventuallyEq (heq_2_1 x hx1)
    · fin_cases k
      · exact (haff_fd 0 0 x).differentiableAt.congr_of_eventuallyEq (heq_0_2 x hx2)
      · exact (haff_fd 2 (-1) x).differentiableAt.congr_of_eventuallyEq (heq_1_2 x hx2)
      · exact (haff_fd (-1) 1 x).differentiableAt.congr_of_eventuallyEq (heq_2_2 x hx2)
  let g₁ : Fin 3 → Euc[1] := ![(-1 : ℝ) • e₀, (1 : ℝ) • e₀, (0 : ℝ) • e₀]
  let g₂ : Fin 3 → Euc[1] := ![(0 : ℝ) • e₀, (-1 : ℝ) • e₀, (1 : ℝ) • e₀]
  have hgrad₁ : ∀ j : Fin 3, ∀ x ∈ Ω₁, gradient (φ j) x = g₁ j := by
    intro j x hx
    fin_cases j
    · rw [(heq_0_1 x hx).gradient_eq, haff_grad]; rfl
    · rw [(heq_1_1 x hx).gradient_eq, haff_grad]; rfl
    · rw [(heq_2_1 x hx).gradient_eq, haff_grad]; rfl
  have hgrad₂ : ∀ j : Fin 3, ∀ x ∈ Ω₂, gradient (φ j) x = g₂ j := by
    intro j x hx
    fin_cases j
    · rw [(heq_0_2 x hx).gradient_eq, haff_grad]; rfl
    · rw [(heq_1_2 x hx).gradient_eq, haff_grad]; rfl
    · rw [(heq_2_2 x hx).gradient_eq, haff_grad]; rfl
  have hφ_cont : ∀ k : Fin 3, Continuous (φ k) := by
    intro k
    have hc : Continuous (fun x : Euc[1] ↦ x.ofLp 0) := PiLp.continuous_apply 2 _ 0
    fin_cases k
    · exact continuous_const.max (continuous_const.sub hc)
    · exact continuous_const.max (continuous_const.sub (hc.sub continuous_const).abs)
    · exact continuous_const.max (hc.sub continuous_const)
  let K : Set Euc[1] := Metric.closedBall 0 2
  have hK_compact : IsCompact K := isCompact_closedBall 0 2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hΩ_sub_K : Ω ⊆ K := by
    intro x hx
    have hx_eq : x = x.ofLp 0 • e₀ := by ext k; fin_cases k; simp [e₀]
    rw [Metric.mem_closedBall, dist_zero_right]
    conv_lhs => rw [hx_eq]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hΩ₁_sub_K : Ω₁ ⊆ K := fun x hx ↦ hΩ_sub_K ⟨hx.1, by linarith [hx.2]⟩
  have hΩ₂_sub_K : Ω₂ ⊆ K := fun x hx ↦ hΩ_sub_K ⟨by linarith [hx.1], hx.2⟩
  have h_int_c : ∀ i j : Fin 3, IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) Ω volume := by
    intro i j
    have h1 : IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) Ω₁ volume :=
      ((hφ_cont i).smul (continuous_const (y := g₁ j))).continuousOn.integrableOn_compact
        hK_compact
        |>.mono_set hΩ₁_sub_K
        |>.congr_fun (fun x hx ↦ by change φ i x • g₁ j = _; rw [hgrad₁ j x hx])
          hΩ₁_open.measurableSet
    have h2 : IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) Ω₂ volume :=
      ((hφ_cont i).smul (continuous_const (y := g₂ j))).continuousOn.integrableOn_compact
        hK_compact
        |>.mono_set hΩ₂_sub_K
        |>.congr_fun (fun x hx ↦ by change φ i x • g₂ j = _; rw [hgrad₂ j x hx])
          hΩ₂_open.measurableSet
    rw [IntegrableOn, hΩU, hU_eq]
    exact h1.union h2
  have h_int_c_U : ∀ i j : Fin 3, IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) U volume :=
    fun i j ↦ by rw [IntegrableOn, ← hΩU]; exact h_int_c i j
  let b_h : Euc[1] → ℝ := fun y ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)), b j * φ j y
  have hbh_sum : b_h = ∑ j ∈ (Finset.univ : Finset (Fin 3)), b j • φ j := by
    funext y; simp [b_h]
  have hgrad_bh : ∀ x ∈ U, gradient b_h x =
      ∑ j ∈ (Finset.univ : Finset (Fin 3)), b j • gradient (φ j) x := fun x hx ↦ by
    apply ext_inner_right ℝ; intro w
    have hfd_sum : HasFDerivAt b_h
        (∑ j ∈ (Finset.univ : Finset (Fin 3)), b j • fderiv ℝ (φ j) x) x := by
      rw [hbh_sum]
      exact HasFDerivAt.sum fun j hj ↦ (h_grad j hj x hx).hasFDerivAt.const_smul (b j)
    rw [inner_gradient_left, hfd_sum.fderiv]
    change (∑ j ∈ (Finset.univ : Finset (Fin 3)), b j • fderiv ℝ (φ j) x) w = _
    rw [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]
  let gb₁ : Euc[1] := ∑ j : Fin 3, b j • g₁ j
  let gb₂ : Euc[1] := ∑ j : Fin 3, b j • g₂ j
  have h_int_part : ∀ i k : Fin 3,
      IntegrableOn (fun x ↦ (φ i x * φ k x) • gradient b_h x) Ω volume := by
    intro i k
    have h1 : IntegrableOn (fun x ↦ (φ i x * φ k x) • gradient b_h x) Ω₁ volume :=
      (((hφ_cont i).mul (hφ_cont k)).smul (continuous_const (y := gb₁))).continuousOn
        |>.integrableOn_compact hK_compact
        |>.mono_set hΩ₁_sub_K
        |>.congr_fun (fun x hx ↦ by
          change (φ i x * φ k x) • gb₁ = _
          rw [hgrad_bh x (hU_eq ▸ Or.inl hx)]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrad₁ j x hx]) hΩ₁_open.measurableSet
    have h2 : IntegrableOn (fun x ↦ (φ i x * φ k x) • gradient b_h x) Ω₂ volume :=
      (((hφ_cont i).mul (hφ_cont k)).smul (continuous_const (y := gb₂))).continuousOn
        |>.integrableOn_compact hK_compact
        |>.mono_set hΩ₂_sub_K
        |>.congr_fun (fun x hx ↦ by
          change (φ i x * φ k x) • gb₂ = _
          rw [hgrad_bh x (hU_eq ▸ Or.inr hx)]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrad₂ j x hx]) hΩ₂_open.measurableSet
    rw [IntegrableOn, hΩU, hU_eq]
    exact h1.union h2
  have h_pou : ∀ x ∈ Ω, ∑ k ∈ (Finset.univ : Finset (Fin 3)), φ k x = 1 := by
    intro x hx
    rw [Fin.sum_univ_three]
    dsimp only [φ]
    by_cases hle : x.ofLp 0 ≤ 1
    · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith [hx.1]), max_eq_left (by linarith)]
      ring
    · have hgt : 1 < x.ofLp 0 := not_le.mp hle
      rw [max_eq_left (by linarith), abs_of_pos (by linarith),
        max_eq_right (by linarith [hx.2]), max_eq_right (by linarith)]
      ring
  have h_supp : ∀ i : Fin 3, ∀ k ∈ (Finset.univ : Finset (Fin 3)), k ∉ stencil i →
      ∀ x ∈ Ω, φ i x * φ k x = 0 := by
    intro i k _ hk x _
    fin_cases i <;> fin_cases k <;>
      first
      | exact False.elim (hk (by decide))
      | (dsimp only [φ]
         rcases le_total (x.ofLp 0) 1 with hle | hge
         · rw [max_eq_left (by linarith : x.ofLp 0 - 1 ≤ 0), mul_zero]
         · rw [max_eq_left (by linarith : 1 - x.ofLp 0 ≤ 0), zero_mul])
      | (dsimp only [φ]
         rcases le_total (x.ofLp 0) 1 with hle | hge
         · rw [max_eq_left (by linarith : x.ofLp 0 - 1 ≤ 0), zero_mul]
         · rw [max_eq_left (by linarith : 1 - x.ofLp 0 ≤ 0), mul_zero])
  have hc_zero : ∀ i : Fin 3, ∀ j ∈ (Finset.univ : Finset (Fin 3)), j ∉ stencil i →
      c i j = 0 := by
    intro i j _ hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (hj (by decide))
      | (change ∫ x in Ω, φ 0 x • gradient (φ 2) x = 0
         rw [hΩU]
         have hz : ∀ x ∈ U, φ 0 x • gradient (φ 2) x = 0 := fun x hx ↦ by
           rcases hx with hx1 | hx2
           · rw [hgrad₁ 2 x hx1]; simp [g₁]
           · dsimp only [φ]; rw [max_eq_left (by linarith [hx2.1]), zero_smul]
         rw [setIntegral_congr_fun hU_open.measurableSet hz, integral_zero])
      | (change ∫ x in Ω, φ 2 x • gradient (φ 0) x = 0
         rw [hΩU]
         have hz : ∀ x ∈ U, φ 2 x • gradient (φ 0) x = 0 := fun x hx ↦ by
           rcases hx with hx1 | hx2
           · dsimp only [φ]; rw [max_eq_left (by linarith [hx1.2]), zero_smul]
           · rw [hgrad₂ 0 x hx2]; simp [g₂]
         rw [setIntegral_congr_fun hU_open.measurableSet hz, integral_zero])
  have hquad_ne : sweSourceQuadrature 9.81 stencil c h b 1 ≠ 0 := by
    have herase1 : (stencil 1).erase 1 = {0, 2} := by decide
    have hquad1 : sweSourceQuadrature 9.81 stencil c h b 1 =
        (9.81 : ℝ) • ((-2 : ℝ) • c 1 0 + (4 : ℝ) • c 1 2) := by
      unfold sweSourceQuadrature
      rw [herase1]
      simp [b, h, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      norm_num
    let f₁ : Euc[1] → ℝ := fun x ↦ (-2 : ℝ) * ⟪e₀, φ 1 x • gradient (φ 0) x⟫
    let f₂ : Euc[1] → ℝ := fun x ↦ (4 : ℝ) * ⟪e₀, φ 1 x • gradient (φ 2) x⟫
    have hinner10 : ⟪e₀, c 1 0⟫ = ∫ x in U, ⟪e₀, φ 1 x • gradient (φ 0) x⟫ := by
      dsimp only [c]; rw [hΩU]
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ e₀).integral_comp_comm (h_int_c_U 1 0)).symm
    have hinner12 : ⟪e₀, c 1 2⟫ = ∫ x in U, ⟪e₀, φ 1 x • gradient (φ 2) x⟫ := by
      dsimp only [c]; rw [hΩU]
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ e₀).integral_comp_comm (h_int_c_U 1 2)).symm
    have hi10 : IntegrableOn f₁ U volume := by
      change Integrable f₁ (volume.restrict U)
      simpa only [f₁, innerSL_apply_apply] using
        ((innerSL ℝ e₀).integrable_comp (h_int_c_U 1 0)).const_mul (-2)
    have hi12 : IntegrableOn f₂ U volume := by
      change Integrable f₂ (volume.restrict U)
      simpa only [f₂, innerSL_apply_apply] using
        ((innerSL ℝ e₀).integrable_comp (h_int_c_U 1 2)).const_mul 4
    have hinner_quad : ⟪e₀, sweSourceQuadrature 9.81 stencil c h b 1⟫ =
        9.81 * ∫ x in U, (f₁ + f₂) x := by
      rw [hquad1, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hinner10, hinner12, ← integral_const_mul, ← integral_const_mul,
        ← integral_add hi10 hi12]
      rfl
    have hf₀_pos : ∀ x ∈ U, 0 < (f₁ + f₂) x := by
      intro x hx
      rcases hx with hx1 | hx2
      · have hφ1 : φ 1 x = x.ofLp 0 := by
          dsimp only [φ]
          rw [abs_of_neg (by linarith [hx1.2]), max_eq_right (by linarith [hx1.1])]
          ring
        dsimp only [Pi.add_apply, f₁, f₂]
        rw [hgrad₁ 0 x hx1, hgrad₁ 2 x hx1]
        simp [g₁, hφ1, real_inner_smul_right, he₀_norm]
        linarith [hx1.1]
      · have hφ1 : φ 1 x = 2 - x.ofLp 0 := by
          dsimp only [φ]
          rw [abs_of_pos (by linarith [hx2.1]), max_eq_right (by linarith [hx2.2])]
          ring
        dsimp only [Pi.add_apply, f₁, f₂]
        rw [hgrad₂ 0 x hx2, hgrad₂ 2 x hx2]
        simp [g₂, hφ1, real_inner_smul_right, he₀_norm]
        linarith [hx2.2]
    have hsupp_f₀ : Function.support (f₁ + f₂) ∩ U = U := by
      ext x; exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(hf₀_pos x hx).ne', hx⟩⟩
    have hU_ne : U.Nonempty := ⟨(1 / 2 : ℝ) • e₀, Or.inl ⟨by simp [e₀], by simp [e₀]; norm_num⟩⟩
    have hint_pos : 0 < ∫ x in U, (f₁ + f₂) x := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hi10.add hi12)).mpr ?_
      · exact ae_restrict_of_forall_mem hU_open.measurableSet fun x hx ↦ (hf₀_pos x hx).le
      · rw [hsupp_f₀]; exact hU_open.measure_pos volume hU_ne
    intro hzero
    have h0 : ⟪e₀, sweSourceQuadrature 9.81 stencil c h b 1⟫ = 0 := by
      rw [hzero, inner_zero_right]
    rw [hinner_quad] at h0
    linarith [mul_pos (by norm_num : (0 : ℝ) < 9.81) hint_pos]
  refine ⟨hU_open, hU_sub, hU_ae, hnot_diff, by simp [b], hquad_ne, fun i ↦ ?_⟩
  exact sweSourceQuadrature_eq_sweSourceConsistent_of_const 9.81 2 stencil Finset.univ hΩ_open
    φ c h b i (by fin_cases i <;> decide) (Finset.subset_univ _) (fun _ _ ↦ rfl)
    (h_supp i) h_pou U hU_open hU_sub hU_ae h_grad (fun k _ ↦ h_int_part i k)
    (fun j _ ↦ h_int_c i j) (fun _ _ ↦ rfl) (hc_zero i)

/-- Target scheme continuity RHS $-\sum_{j \in \mathcal{N}_i \setminus \{i\}}
((h\mathbf{v})_j - (h\mathbf{v})_i)^\top \mathbf{c}_{ij}$. -/
def sweTargetMassRhs [DecidableEq ι] (stencil : ι → Finset ι) (c : ι → ι → Euc[d])
    (hv : ι → Euc[d]) (i : ι) : ℝ :=
  -∑ j ∈ (stencil i).erase i, ⟪hv j - hv i, c i j⟫

@[grind =]
theorem sweTargetMassRhs_apply [DecidableEq ι] (stencil : ι → Finset ι) (c : ι → ι → Euc[d])
    (hv : ι → Euc[d]) (i : ι) :
    sweTargetMassRhs stencil c hv i =
      -∑ j ∈ (stencil i).erase i, ⟪hv j - hv i, c i j⟫ := by
  rfl

/-- Target scheme momentum RHS
$-\sum_{j \in \mathcal{N}_i \setminus \{i\}} [\mathbf{f}_j^{h\mathbf{v}} -
\mathbf{f}_i^{h\mathbf{v}} + g \frac{h_i + h_j}{2} (b_j - b_i) \mathcal{I}]\,\mathbf{c}_{ij}$. -/
def sweTargetMomRhs [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) : Euc[d] :=
  -∑ j ∈ (stencil i).erase i,
    (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j) +
      (g * ((h i + h j) / 2 * (b j - b i))) • c i j)

@[grind =]
theorem sweTargetMomRhs_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) :
    sweTargetMomRhs g stencil c h b hv i =
      -∑ j ∈ (stencil i).erase i,
        (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j) +
          (g * ((h i + h j) / 2 * (b j - b i))) • c i j) := by
  rfl

/-- Discrete lake-at-rest equilibrium predicate: $h_i \ge 0$, zero discharge
$(h\mathbf{v})_i = \vec{0}$ and zero velocity $\mathbf{v}_i = \vec{0}$ everywhere, and for every
edge $j \in \mathcal{N}_i \setminus \{i\}$, either both nodes are dry ($h_i = h_j = 0$) or the
free surface elevation is equal ($h_i + b_i = h_j + b_j$). -/
def IsDiscreteLakeAtRest [DecidableEq ι] (stencil : ι → Finset ι) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) : Prop :=
  (∀ i, 0 ≤ h i) ∧
  (∀ i, hv i = 0) ∧
  (∀ i, v i = 0) ∧
  ∀ i, ∀ j ∈ (stencil i).erase i, (h i = 0 ∧ h j = 0) ∨ h i + b i = h j + b j

@[grind =]
theorem isDiscreteLakeAtRest_iff [DecidableEq ι] {stencil : ι → Finset ι} {h b : ι → ℝ}
    {hv v : ι → Euc[d]} :
    IsDiscreteLakeAtRest stencil h b hv v ↔
      (∀ i, 0 ≤ h i) ∧ (∀ i, hv i = 0) ∧ (∀ i, v i = 0) ∧
        ∀ i, ∀ j ∈ (stencil i).erase i, (h i = 0 ∧ h j = 0) ∨ h i + b i = h j + b j := by
  rfl

/-- Identity rewriting each edge term of `sweTargetMomRhs` when discharge vanishes:
$\mathbf{f}_j^{h\mathbf{v}} - \mathbf{f}_i^{h\mathbf{v}} + g\frac{h_i + h_j}{2}(b_j - b_i)
\mathcal{I} = \frac{g}{2}(h_j + h_i)(h_j + b_j - (h_i + b_i))\mathcal{I}$. -/
theorem sweTargetMom_edge_of_discharge_zero (g : ℝ) (h_i h_j b_i b_j : ℝ) (c_ij : Euc[d]) :
    sweMomFlux g h_j 0 c_ij - sweMomFlux g h_i 0 c_ij +
        (g * ((h_i + h_j) / 2 * (b_j - b_i))) • c_ij =
      (g / 2 * (h_j + h_i) * ((h_j + b_j) - (h_i + b_i))) • c_ij := by
  rw [sweMomFlux_apply, sweMomFlux_apply]
  simp only [inner_zero_left, mul_zero, zero_smul, zero_add]
  rw [← sub_smul, ← add_smul]
  congr 1; ring

/-- Exact edge characterization of well-balancedness: for $g > 0$, $h_i, h_j
\ge 0$, zero discharge, and $\mathbf{c}_{ij} \neq \vec{0}$, an edge contribution in the target
momentum scheme vanishes iff $h_i = h_j = 0$ or $H_i = H_j$. -/
theorem sweTargetMomRhs_edge_eq_zero_iff {g : ℝ} (hg : 0 < g) {h_i h_j b_i b_j : ℝ}
    (hhi : 0 ≤ h_i) (hhj : 0 ≤ h_j) {c_ij : Euc[d]} (hc : c_ij ≠ 0) :
    sweMomFlux g h_j 0 c_ij - sweMomFlux g h_i 0 c_ij +
        (g * ((h_i + h_j) / 2 * (b_j - b_i))) • c_ij = 0 ↔
      (h_i = 0 ∧ h_j = 0) ∨ h_i + b_i = h_j + b_j := by
  rw [sweTargetMom_edge_of_discharge_zero, smul_eq_zero, or_iff_left hc, mul_eq_zero]
  have hg2 : g / 2 ≠ 0 := (half_pos hg).ne'
  rw [mul_eq_zero, or_iff_right hg2, sub_eq_zero]
  constructor
  · rintro (hsum | hH)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr hH.symm
  · rintro (⟨rfl, rfl⟩ | hH)
    · exact Or.inl (by ring)
    · exact Or.inr hH.symm

/-- Exact lake-at-rest well-balancedness of the quadrature-based target scheme: under
`IsDiscreteLakeAtRest`, both `sweTargetMassRhs` and
`sweTargetMomRhs` vanish identically. -/
theorem sweTarget_wellBalanced_of_isDiscreteLakeAtRest [DecidableEq ι] {g : ℝ}
    {stencil : ι → Finset ι} {c : ι → ι → Euc[d]} {h b : ι → ℝ} {hv v : ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (i : ι) :
    sweTargetMassRhs stencil c hv i = 0 ∧
      sweTargetMomRhs g stencil c h b hv i = 0 := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨_, hhv, _, hwb⟩
  constructor
  · rw [sweTargetMassRhs_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hhv j, hhv i]
  · rw [sweTargetMomRhs_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hhv j, hhv i, sweTargetMom_edge_of_discharge_zero]
    rcases hwb i j hj with ⟨hi0, hj0⟩ | hH
    · simp [hi0, hj0]
    · simp [hH]

end TargetSchemeAndWellBalancedness

end Papers.arxiv_2207_07261

end
