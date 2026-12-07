module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v2,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

/-!
# Core Definitions for Singular Stochastic Elliptic PDEs (`arXiv:2202.09628v2`)

Shared definitions and canonical carrier interfaces for the formalization of
I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic
PDEs* (`arXiv:2202.09628v2`).

## Main declarations

- `Papers.arxiv_2202_09628.InvertibleCompactOperator`: closed invertible operator on
  $L^2(\mathcal{S})$ represented via its compact bounded inverse $H^{-1}$ (Section 2.1).
- `Papers.arxiv_2202_09628.EllipticHeatKernelOperator`: shifted elliptic operator $-H_c = -H + c$
  on a closed Riemannian surface $(\mathcal{S}, g)$ with energy Hilbert space $\mathscr{E}$,
  compact embeddings into $L^q(\mathcal{S})$, and symmetric positive heat kernel $p_t(x, y)$
  satisfying two-sided Gaussian bounds and exponential decay (Section 2.1).
- `Papers.arxiv_2202_09628.IsKatoClass`, `Papers.arxiv_2202_09628.resolventKernel`,
  `Papers.arxiv_2202_09628.resolventApplyNonneg`, `Papers.arxiv_2202_09628.greenFunction`:
  Kato class potentials, resolvent kernel, and Green function (Section 2.2).
- `Papers.arxiv_2202_09628.IsRiemannianWhiteNoise`: centered Gaussian spatial white noise on
  $(\mathcal{S}, g)$ (Section 1).
- `Papers.arxiv_2202_09628.not_finiteDimensional_lp2_riemannianVolume`,
  `Papers.arxiv_2202_09628.not_finiteDimensional_energy`: infinite-dimensionality of
  $L^2(\mathcal{S})$ and $\mathscr{E}$ on nonempty atomless compact Riemannian manifolds.
- `Papers.arxiv_2202_09628.primitiveF`, `Papers.arxiv_2202_09628.energyFunctional`,
  `Papers.arxiv_2202_09628.IsWeakSolution`, `Papers.arxiv_2202_09628.IsWeakSolutionUnshifted`,
  `Papers.arxiv_2202_09628.SatisfiesAssumptionA`,
  `Papers.arxiv_2202_09628.SatisfiesAssumptionARepaired`: energy functional, weak solutions, and
  superlinear growth hypotheses (Section 3).

## Source correspondence

- `main.tex` (`arXiv:2202.09628v2`):
  - Section 1 & Section 2.1:
    `IsRiemannianWhiteNoise`, `InvertibleCompactOperator`, `EllipticHeatKernelOperator`.
  - Section 2.2: `IsKatoClass`, `resolventKernel`,
    `resolventApplyNonneg`, `greenFunction`.
  - Section 3 (, , ,
    Assumption (A)): `primitiveF`, `energyFunctional`, `IsWeakSolution`, `IsWeakSolutionUnshifted`,
    `SatisfiesAssumptionA`, `SatisfiesAssumptionARepaired`.

## Formalization notes

See `Papers/arxiv_2202_09628/README.md` (`## Formalization Notes`) for the nondegeneracy condition
included in `SatisfiesAssumptionARepaired`.
-/

public section

open Bundle Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

/-! ### Invertible compact-resolvent operator (Section 2.1, Proposition 1) -/

section InvertibleOp

universe uE uH uS

variable {ME : Type uE} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type uH} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type uS} [TopologicalSpace S] [ChartedSpace MH S] [IsManifold I 1 S]
  [MeasurableSpace S] [BorelSpace S] [LindelofSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

variable (I S) in
/-- A closed invertible linear operator $H : \mathfrak{D}(H) \to L^2(\mathcal{S})$ with compact
bounded inverse $H^{-1} : L^2(\mathcal{S}) \to L^2(\mathcal{S})$, capturing the operator-theoretic
properties of the Anderson operator used in the fixed-point existence result. -/
structure InvertibleCompactOperator where
  /-- The compact bounded inverse $H^{-1} : L^2(\mathcal{S}) \to L^2(\mathcal{S})$. -/
  invOp : Lp ℝ 2 (TauCeti.riemannianVolume I S) →L[ℝ] Lp ℝ 2 (TauCeti.riemannianVolume I S)
  /-- Injectivity of $H^{-1}$ (so $H$ is well-defined on $\mathfrak{D}(H) = \mathrm{ran}(H^{-1})$).
  -/
  invOp_injective : Function.Injective invOp
  /-- Compactness of $H^{-1}$ on $L^2(\mathcal{S})$. -/
  invOp_compact : IsCompactOperator invOp

/-- The operator domain $\mathfrak{D}(H) = \mathrm{ran}(H^{-1}) \subseteq L^2(\mathcal{S})$. -/
noncomputable def InvertibleCompactOperator.domain (op : InvertibleCompactOperator I S) :
    Submodule ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I S)) :=
  LinearMap.range op.invOp.toLinearMap

/-- Definitional characterization of `InvertibleCompactOperator.domain`. -/
theorem InvertibleCompactOperator.domain_def (op : InvertibleCompactOperator I S) :
    op.domain = LinearMap.range op.invOp.toLinearMap := by
  rfl

/-- Membership in $\mathfrak{D}(H)$ means lying in the range of $H^{-1}$. -/
@[grind =] theorem InvertibleCompactOperator.mem_domain_iff
    (op : InvertibleCompactOperator I S) (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    u ∈ op.domain ↔ ∃ w : Lp ℝ 2 (TauCeti.riemannianVolume I S), op.invOp w = u := by
  rfl

/-- An element $u \in \mathfrak{D}(H)$ solves $-Hu = g$ iff $u = -H^{-1} g$. -/
def InvertibleCompactOperator.SolvesNegEq (op : InvertibleCompactOperator I S)
    (u g : Lp ℝ 2 (TauCeti.riemannianVolume I S)) : Prop :=
  op.invOp (-g) = u

/-- Definitional characterization of `InvertibleCompactOperator.SolvesNegEq`. -/
theorem InvertibleCompactOperator.solvesNegEq_def (op : InvertibleCompactOperator I S)
    (u g : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    op.SolvesNegEq u g = (op.invOp (-g) = u) := by
  rfl

/-- Characterization of `SolvesNegEq`. -/
@[simp, grind =] theorem InvertibleCompactOperator.solvesNegEq_iff
    (op : InvertibleCompactOperator I S) (u g : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    op.SolvesNegEq u g ↔ op.invOp (-g) = u := by
  rfl

/-- Every solution of $-Hu = g$ belongs to $\mathfrak{D}(H)$. -/
theorem InvertibleCompactOperator.SolvesNegEq.mem_domain {op : InvertibleCompactOperator I S}
    {u g : Lp ℝ 2 (TauCeti.riemannianVolume I S)} (h : op.SolvesNegEq u g) : u ∈ op.domain :=
  ⟨-g, h⟩

end InvertibleOp

/-! ### Shifted elliptic heat-kernel operator (Section 2.1) -/

section HeatKernelOp

universe uE uH uS uOp

variable {ME : Type uE} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type uH} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type uS} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

variable (I S) in
/-- A shifted elliptic operator $-H_c = -H + c$ on a closed Riemannian surface $(\mathcal{S}, g)$
equipped with its energy Hilbert space $\mathscr{E}$, compact $L^q(\mathcal{S})$ embeddings,
and positive symmetric heat kernel $p_t(x, y)$ satisfying two-sided 2D Gaussian bounds,
exponential decay, and resolvent compatibility (Section 2.1). -/
structure EllipticHeatKernelOperator where
  /-- Energy Hilbert space $\mathscr{E}$. -/
  Energy : Type uOp
  /-- Normed additive group structure on `Energy`. -/
  [instNormedAddCommGroup : NormedAddCommGroup Energy]
  /-- Real inner product space structure on `Energy`. -/
  [instInnerProductSpace : InnerProductSpace ℝ Energy]
  /-- Completeness of `Energy`. -/
  [instCompleteSpace : CompleteSpace Energy]
  /-- Constant shift $c \in \mathbb{R}$ relating $-H_c = -H + c$ to $-H$. -/
  shift : ℝ
  /-- Continuous embedding $\mathscr{E} \hookrightarrow L^2(\mathcal{S})$. -/
  toL2 : Energy →L[ℝ] Lp ℝ 2 (TauCeti.riemannianVolume I S)
  /-- Injectivity of $\mathscr{E} \hookrightarrow L^2(\mathcal{S})$. -/
  toL2_injective : Function.Injective toL2
  /-- Density of $\mathscr{E}$ in $L^2(\mathcal{S})$. -/
  toL2_denseRange : DenseRange toL2
  /-- Continuous embeddings $\mathscr{E} \hookrightarrow L^q(\mathcal{S})$ for all
  $1 < q < \infty$. -/
  toLq : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 1 < q → q ≠ ∞ →
    Energy →L[ℝ] Lp ℝ q (TauCeti.riemannianVolume I S)
  /-- Compactness of $\mathscr{E} \hookrightarrow L^q(\mathcal{S})$ for every $1 < q < \infty$. -/
  toLq_compact : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞),
    IsCompactOperator (toLq q hq hq_top)
  /-- Compatibility of `toLq` and `toL2` almost everywhere. -/
  toLq_ae_eq_toL2 : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) (u : Energy),
    (toLq q hq hq_top u : S → ℝ) =ᵐ[TauCeti.riemannianVolume I S] (toL2 u : S → ℝ)
  /-- Heat kernel $p_t(x, y)$ of $e^{t H_c}$ for $t > 0$. -/
  heatKernel : ℝ → S → S → ℝ
  /-- Joint measurability of $(t, x, y) \mapsto p_t(x, y)$. -/
  heatKernel_measurable : Measurable (fun p : (ℝ × S) × S ↦ heatKernel p.1.1 p.1.2 p.2)
  /-- Strict positivity of $p_t(x, y)$ for $t > 0$. -/
  heatKernel_pos : ∀ {t : ℝ}, 0 < t → ∀ x y : S, 0 < heatKernel t x y
  /-- Symmetry $p_t(x, y) = p_t(y, x)$ for $t > 0$. -/
  heatKernel_symm : ∀ {t : ℝ}, 0 < t → ∀ x y : S, heatKernel t x y = heatKernel t y x
  /-- Continuity of $x \mapsto p_t(x, y)$ for fixed $t > 0$ and $y \in S$. -/
  heatKernel_continuous_left : ∀ {t : ℝ}, 0 < t → ∀ y : S, Continuous (fun x ↦ heatKernel t x y)
  /-- Semigroup identity $p_{s+t}(x, y) = \int_{\mathcal{S}} p_s(x, z) p_t(z, y)\,dz$. -/
  heatKernel_semigroup : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y : S,
    heatKernel (s + t) x y =
      ∫ z, heatKernel s x z * heatKernel t z y ∂(TauCeti.riemannianVolume I S)
  /-- First Gaussian heat kernel constant $a_1 > 0$. -/
  gaussConst₁ : ℝ
  /-- Second Gaussian heat kernel constant $a_2 > 0$. -/
  gaussConst₂ : ℝ
  /-- Positivity of $a_1$. -/
  gaussConst₁_pos : 0 < gaussConst₁
  /-- Positivity of $a_2$. -/
  gaussConst₂_pos : 0 < gaussConst₂
  /-- Gaussian lower bound on $t \in (0, 1]$. -/
  heatKernel_lower : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x y : S,
    (1 / (gaussConst₁ * t)) * Real.exp (-gaussConst₂ * dist x y ^ 2 / t) ≤ heatKernel t x y
  /-- Gaussian upper bound on $t \in (0, 1]$. -/
  heatKernel_upper : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x y : S,
    heatKernel t x y ≤ (gaussConst₁ / t) * Real.exp (-dist x y ^ 2 / (gaussConst₂ * t))
  /-- Exponential decay rate $\varepsilon > 0$ for $e^{t H_c}\mathbf{1} \le e^{-t\varepsilon}$. -/
  decayRate : ℝ
  /-- Positivity of $\varepsilon$. -/
  decayRate_pos : 0 < decayRate
  /-- Uniform exponential decay $\int_{\mathcal{S}} p_t(x, y)\,dy \le e^{-t\varepsilon}$. -/
  heatKernel_integral_le : ∀ {t : ℝ}, 0 < t → ∀ x : S,
    ∫ y, heatKernel t x y ∂(TauCeti.riemannianVolume I S) ≤ Real.exp (-t * decayRate)
  /-- Resolvent operator $R_\lambda = (-H_c + \lambda)^{-1} : L^2(\mathcal{S}) \to \mathscr{E}$
  for $\lambda \ge 0$. -/
  resolvent : ∀ lam : ℝ, 0 ≤ lam → Lp ℝ 2 (TauCeti.riemannianVolume I S) →L[ℝ] Energy
  /-- Variational characterization of $R_\lambda = (-H_c + \lambda)^{-1}$. -/
  resolvent_inner_eq : ∀ (lam : ℝ) (hlam : 0 ≤ lam)
      (f : Lp ℝ 2 (TauCeti.riemannianVolume I S)) (v : Energy),
    @inner ℝ Energy instInnerProductSpace.toInner (resolvent lam hlam f) v +
      lam * ⟪toL2 (resolvent lam hlam f), toL2 v⟫_ℝ = ⟪f, toL2 v⟫_ℝ
  /-- Positivity preservation of $R_\lambda$ on nonnegative $L^2$ functions. -/
  resolvent_nonneg_ae : ∀ (lam : ℝ) (hlam : 0 ≤ lam)
      (f : Lp ℝ 2 (TauCeti.riemannianVolume I S)),
    (∀ᵐ x ∂(TauCeti.riemannianVolume I S), 0 ≤ f x) →
    ∀ᵐ x ∂(TauCeti.riemannianVolume I S), 0 ≤ (toL2 (resolvent lam hlam f)) x
  /-- Spectral Laplace-transform kernel representation of $R_\lambda$ on nonnegative $L^2$
  functions. -/
  resolvent_ae_eq_lintegral : ∀ (lam : ℝ) (hlam : 0 ≤ lam)
      (f : Lp ℝ 2 (TauCeti.riemannianVolume I S)),
    (∀ᵐ x ∂(TauCeti.riemannianVolume I S), 0 ≤ f x) →
    ∀ᵐ x ∂(TauCeti.riemannianVolume I S),
      ENNReal.ofReal ((toL2 (resolvent lam hlam f)) x) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
          ∫⁻ y, ENNReal.ofReal (heatKernel t x y) * ENNReal.ofReal (f y)
            ∂(TauCeti.riemannianVolume I S)

/-- Normed additive group instance on the energy space `op.Energy`. -/
scoped instance instNormedAddCommGroupEnergy (op : EllipticHeatKernelOperator I S) :
    NormedAddCommGroup op.Energy :=
  op.instNormedAddCommGroup

/-- Real inner product space instance on the energy space `op.Energy`. -/
scoped instance instInnerProductSpaceEnergy (op : EllipticHeatKernelOperator I S) :
    InnerProductSpace ℝ op.Energy :=
  op.instInnerProductSpace

/-- Completeness instance on the energy space `op.Energy`. -/
scoped instance instCompleteSpaceEnergy (op : EllipticHeatKernelOperator I S) :
    CompleteSpace op.Energy :=
  op.instCompleteSpace

/-- Compactness of `op.toL2` derived from `op.toLq_compact 2`. -/
theorem EllipticHeatKernelOperator.toL2_compact (op : EllipticHeatKernelOperator I S) :
    IsCompactOperator op.toL2 := by
  have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hcomp := op.toLq_compact 2 h2 h2_top
  have heq : (op.toL2 : op.Energy → Lp ℝ 2 (TauCeti.riemannianVolume I S)) =
      (op.toLq 2 h2 h2_top : op.Energy → Lp ℝ 2 (TauCeti.riemannianVolume I S)) := by
    funext u
    exact Lp.ext (op.toLq_ae_eq_toL2 2 h2 h2_top u).symm
  rw [heq]
  exact hcomp

/-- Resolvent kernel
$R_\lambda(x, y) = \int_0^\infty e^{-\lambda t} p_t(x, y)\,\mathrm{d}t \in [0, \infty]$. -/
noncomputable def resolventKernel (op : EllipticHeatKernelOperator I S) (lam : ℝ) (x y : S) :
    ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t) * op.heatKernel t x y)

/-- Definitional characterization of `resolventKernel`. -/
theorem resolventKernel_def (op : EllipticHeatKernelOperator I S) (lam : ℝ) (x y : S) :
    resolventKernel op lam x y =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t) * op.heatKernel t x y) := by
  rfl

/-- The Green function $G(x, y) = \int_0^\infty p_t(x, y)\,\mathrm{d}t \in [0, \infty]$ of $-H_c$.
-/
noncomputable def greenFunction (op : EllipticHeatKernelOperator I S) (x y : S) : ℝ≥0∞ :=
  resolventKernel op 0 x y

/-- Definitional characterization of `greenFunction`. -/
theorem greenFunction_def (op : EllipticHeatKernelOperator I S) (x y : S) :
    greenFunction op x y = resolventKernel op 0 x y := by
  rfl

/-- Pointwise extended action of $(-H_c + \lambda)^{-1}$ on $|u|$:
$((-H_c + \lambda)^{-1} |u|)(z) = \int_0^\infty e^{-\lambda t} \int_{\mathcal{S}} p_t(z, y) |u(y)|
\,\mathrm{d}y\,\mathrm{d}t \in [0, \infty]$. -/
noncomputable def resolventApplyNonneg (op : EllipticHeatKernelOperator I S) (lam : ℝ)
    (u : S → ℝ) (z : S) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
    ∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |u y|) ∂(TauCeti.riemannianVolume I S)

/-- Definitional characterization of `resolventApplyNonneg`. -/
theorem resolventApplyNonneg_def (op : EllipticHeatKernelOperator I S) (lam : ℝ)
    (u : S → ℝ) (z : S) :
    resolventApplyNonneg op lam u z =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
        ∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |u y|)
          ∂(TauCeti.riemannianVolume I S) := by
  rfl

/-- The $L^\infty$ supremum $\|(-H_c + \lambda)^{-1} |a|\|_\infty \in [0, \infty]$. -/
noncomputable def resolventSupNorm (op : EllipticHeatKernelOperator I S) (lam : ℝ) (a : S → ℝ) :
    ℝ≥0∞ :=
  ⨆ z : S, resolventApplyNonneg op lam a z

/-- Definitional characterization of `resolventSupNorm`. -/
theorem resolventSupNorm_def (op : EllipticHeatKernelOperator I S) (lam : ℝ) (a : S → ℝ) :
    resolventSupNorm op lam a = ⨆ z : S, resolventApplyNonneg op lam a z := by
  rfl

/-- Short-time heat-kernel integral supremum
$\sup_{x \in \mathcal{S}} \int_0^T \int_{\mathcal{S}} p_s(x, y) |a(y)|\,\mathrm{d}y\,\mathrm{d}s$.
-/
noncomputable def heatKernelTimeSup (op : EllipticHeatKernelOperator I S) (a : S → ℝ) (T : ℝ) :
    ℝ≥0∞ :=
  ⨆ x : S, ∫⁻ s in Set.Ioo (0 : ℝ) T,
    ∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(TauCeti.riemannianVolume I S)

/-- Definitional characterization of `heatKernelTimeSup`. -/
theorem heatKernelTimeSup_def (op : EllipticHeatKernelOperator I S) (a : S → ℝ) (T : ℝ) :
    heatKernelTimeSup op a T =
      ⨆ x : S, ∫⁻ s in Set.Ioo (0 : ℝ) T,
        ∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|)
          ∂(TauCeti.riemannianVolume I S) := by
  rfl

end HeatKernelOp

/-! ### Kato class potentials (Section 2.2) -/

section KatoDef

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] (I : ModelWithCorners ℝ ME MH)
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- A measurable potential $a : \mathcal{S} \to \mathbb{R}$ belongs to the **Kato class** on
$(\mathcal{S}, g)$ if
$$\lim_{r \to 0^+} \sup_{x \in \mathcal{S}}
  \int_{d(x, y) < r} |\ln d(x, y)| \, |a(y)| \, \mathrm{d}y = 0.$$ -/
def IsKatoClass (a : S → ℝ) : Prop :=
  AEStronglyMeasurable a (TauCeti.riemannianVolume I S) ∧
    Tendsto
      (fun r : ℝ ↦ ⨆ x : S,
        ∫⁻ y in Metric.ball x r,
          ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(TauCeti.riemannianVolume I S))
      (𝓝[>] 0) (𝓝 0)

/-- Definitional characterization of `IsKatoClass`. -/
theorem isKatoClass_def (a : S → ℝ) :
    IsKatoClass I a =
      (AEStronglyMeasurable a (TauCeti.riemannianVolume I S) ∧
        Tendsto
          (fun r : ℝ ↦ ⨆ x : S,
            ∫⁻ y in Metric.ball x r,
              ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(TauCeti.riemannianVolume I S))
          (𝓝[>] 0) (𝓝 0)) := by
  rfl

/-- Characterization of `IsKatoClass`. -/
@[grind =] theorem isKatoClass_iff (a : S → ℝ) :
    IsKatoClass I a ↔
      AEStronglyMeasurable a (TauCeti.riemannianVolume I S) ∧
        Tendsto
          (fun r : ℝ ↦ ⨆ x : S,
            ∫⁻ y in Metric.ball x r,
              ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(TauCeti.riemannianVolume I S))
          (𝓝[>] 0) (𝓝 0) := by
  rfl

end KatoDef

/-! ### Spatial white noise -/

section WhiteNoise

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] (I : ModelWithCorners ℝ ME MH)
  {S : Type*} [TopologicalSpace S] [ChartedSpace MH S] [IsManifold I 1 S]
  [MeasurableSpace S] [BorelSpace S] [LindelofSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- Spatial white noise $\xi$ on a Riemannian manifold $(\mathcal{S}, g)$: a centered Gaussian
isonormal process indexed by $L^2(\mathcal{S}, \mathrm{vol}_g)$ with covariance
$\mathbb{E}[\xi(f_1)\xi(f_2)] = \int_{\mathcal{S}} f_1 f_2\,\mathrm{d}\mathrm{vol}_g$. -/
structure IsRiemannianWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : (S → ℝ) → Ω → ℝ) : Prop where
  /-- Joint Gaussianity of the process $\xi$. -/
  isGaussianProcess : IsGaussianProcess ξ μ
  /-- Vanishing at $0$ almost surely. -/
  map_zero : ξ 0 =ᵐ[μ] 0
  /-- Almost-sure additivity on $L^2(\mathcal{S})$. -/
  map_add : ∀ f₁ f₂ : S → ℝ, MemLp f₁ 2 (TauCeti.riemannianVolume I S) →
    MemLp f₂ 2 (TauCeti.riemannianVolume I S) → ξ (f₁ + f₂) =ᵐ[μ] ξ f₁ + ξ f₂
  /-- Almost-sure scalar homogeneity on $L^2(\mathcal{S})$. -/
  map_smul : ∀ (c : ℝ) (f : S → ℝ), MemLp f 2 (TauCeti.riemannianVolume I S) →
    ξ (c • f) =ᵐ[μ] c • ξ f
  /-- Zero mean on $L^2(\mathcal{S})$. -/
  integral_eq_zero : ∀ f : S → ℝ, MemLp f 2 (TauCeti.riemannianVolume I S) →
    ∫ ω, ξ f ω ∂μ = 0
  /-- $L^2$ covariance isometry $\mathbb{E}[\xi(f_1)\xi(f_2)] = \int_{\mathcal{S}} f_1 f_2$. -/
  integral_mul_eq : ∀ f₁ f₂ : S → ℝ, MemLp f₁ 2 (TauCeti.riemannianVolume I S) →
    MemLp f₂ 2 (TauCeti.riemannianVolume I S) →
    ∫ ω, ξ f₁ ω * ξ f₂ ω ∂μ = ∫ x, f₁ x * f₂ x ∂(TauCeti.riemannianVolume I S)

end WhiteNoise

section InfiniteDim

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- On any nonempty compact Riemannian manifold whose Riemannian volume measure is atomless,
the Hilbert space $L^2(\mathcal{S})$ is infinite-dimensional. -/
theorem not_finiteDimensional_lp2_riemannianVolume [Nonempty S]
    [NullSingletonClass (TauCeti.riemannianVolume I S)] :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I S)) := by
  let μ := TauCeti.riemannianVolume I S
  have _ : Infinite S := by
    by_contra hnot_inf
    have _ : Finite S := not_infinite_iff_finite.mp hnot_inf
    have _ : Fintype S := Fintype.ofFinite S
    have huniv_ne : μ Set.univ ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty
    have huniv_zero : μ Set.univ = 0 := by
      have hcov : (Set.univ : Set S) = ⋃ x : S, ({x} : Set S) := by ext x; simp
      rw [hcov]
      exact measure_iUnion_null fun x ↦ measure_singleton x
    exact huniv_ne huniv_zero
  classical
  intro hfin
  let n : ℕ := Module.finrank ℝ (Lp ℝ 2 μ) + 1
  let x : Fin n → S := fun i ↦ Infinite.natEmbedding S i.1
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext ((Infinite.natEmbedding S).injective hij)
  have hrad : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧
      ∀ j : Fin n, j ≠ i → r < dist (x i) (x j) / 2 := fun i ↦ by
    let T : Finset (Fin n) := Finset.univ.erase i
    rcases T.eq_empty_or_nonempty with hT_empty | hT_ne
    · refine ⟨1, zero_lt_one, fun j hj ↦ ?_⟩
      exfalso
      have : j ∈ T := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      rw [hT_empty] at this
      exact Finset.notMem_empty j this
    · let m : ℝ := T.inf' hT_ne (fun j ↦ dist (x i) (x j))
      have hm_pos : 0 < m :=
        (Finset.lt_inf'_iff hT_ne).mpr fun j hj ↦
          dist_pos.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hx_inj h.symm)
      refine ⟨m / 3, by positivity, fun j hj ↦ ?_⟩
      have hjm := Finset.inf'_le (f := fun j ↦ dist (x i) (x j))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      linarith
  choose r hr_pos hr_sep using hrad
  let U : Fin n → Set S := fun i ↦ Metric.ball (x i) (r i)
  have hU_meas : ∀ i : Fin n, MeasurableSet (U i) := fun _ ↦ Metric.isOpen_ball.measurableSet
  have hU_fin : ∀ i : Fin n, μ (U i) ≠ (⊤ : ℝ≥0∞) := fun _ ↦ measure_ne_top μ _
  let e : Fin n → Lp ℝ 2 μ := fun i ↦ indicatorConstLp 2 (hU_meas i) (hU_fin i) (1 : ℝ)
  have he_nz : ∀ i : Fin n, e i ≠ 0 := fun i ↦ by
    rw [← norm_pos_iff, norm_indicatorConstLp (by norm_num) (by simp)]
    have hne_μ : μ (U i) ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos (U i) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (hr_pos i))
    have hreal_pos : 0 < μ.real (U i) := ENNReal.toReal_pos hne_μ (hU_fin i)
    rw [norm_one, one_mul]
    exact Real.rpow_pos_of_pos hreal_pos _
  have he_orth : Pairwise fun i j ↦ ⟪e i, e j⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only [e]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
    have hdisj : Disjoint (U i) (U j) := by
      refine Metric.ball_disjoint_ball ?_
      have h1 := hr_sep i j hij.symm
      have h2 := hr_sep j i hij
      rw [dist_comm (x j) (x i)] at h2
      linarith
    rw [hdisj.inter_eq, measureReal_empty]
  have hli : LinearIndependent ℝ e := linearIndependent_of_ne_zero_of_inner_eq_zero he_nz he_orth
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  dsimp only [n] at hle
  omega

/-- On any nonempty compact Riemannian manifold whose Riemannian volume measure is atomless,
the energy Hilbert space $\mathscr{E}$ of every `EllipticHeatKernelOperator` is
infinite-dimensional. -/
theorem not_finiteDimensional_energy [Nonempty S]
    [NullSingletonClass (TauCeti.riemannianVolume I S)]
    (op : EllipticHeatKernelOperator I S) :
    ¬ FiniteDimensional ℝ op.Energy := by
  let μ := TauCeti.riemannianVolume I S
  have hnot_L2 : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) :=
    not_finiteDimensional_lp2_riemannianVolume (I := I) (S := S)
  intro hfin_E
  have hfin_range : FiniteDimensional ℝ (LinearMap.range op.toL2.toLinearMap) :=
    Module.Finite.range op.toL2.toLinearMap
  have hclosed_range : IsClosed (LinearMap.range op.toL2.toLinearMap : Set (Lp ℝ 2 μ)) :=
    Submodule.isClosed_of_finiteDimensional _
  have htop : (LinearMap.range op.toL2.toLinearMap : Submodule ℝ (Lp ℝ 2 μ)) = ⊤ := by
    rw [← SetLike.coe_set_eq]
    change (LinearMap.range op.toL2.toLinearMap : Set (Lp ℝ 2 μ)) = Set.univ
    rw [← hclosed_range.closure_eq]
    exact op.toL2_denseRange.closure_eq
  have _ : FiniteDimensional ℝ (⊤ : Submodule ℝ (Lp ℝ 2 μ)) := htop ▸ hfin_range
  exact hnot_L2 (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := Lp ℝ 2 μ)))

end InfiniteDim

/-! ### Primitive, energy functional, weak solutions, and Assumption (A) (Section 3) -/

section Primitive

variable {S : Type*}

/-- Primitive $F(x, z) = \int_0^z f(x, r)\,\mathrm{d}r$ of a nonlinearity $f : S \times \mathbb{R}
\to \mathbb{R}$ (Equation `\eqref{EqDefnF}`). -/
noncomputable def primitiveF (f : S → ℝ → ℝ) (x : S) (z : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..z, f x r

/-- Definitional characterization of `primitiveF`. -/
theorem primitiveF_def (f : S → ℝ → ℝ) (x : S) (z : ℝ) :
    primitiveF f x z = ∫ r in (0 : ℝ)..z, f x r := by
  rfl

/-- `primitiveF` vanishes at $z = 0$. -/
@[simp, grind =] theorem primitiveF_zero (f : S → ℝ → ℝ) (x : S) : primitiveF f x 0 = 0 := by
  simp [primitiveF]

end Primitive

section EnergyDefs

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- Energy functional $\Phi(u) = \frac{1}{2}\|u\|_{\mathscr{E}}^2 +
\int_{\mathcal{S}} \left(\frac{1}{2} a(x) u(x)^2 - F(x, u(x))\right)\,\mathrm{d}x$ on
$\mathscr{E}$ associated with $-H_c u + a u = f(\cdot, u)$. -/
noncomputable def energyFunctional (op : EllipticHeatKernelOperator I S) (a : S → ℝ)
    (f : S → ℝ → ℝ) (u : op.Energy) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 +
    ∫ x, ((1 / 2 : ℝ) * a x * (op.toL2 u x) ^ 2 - primitiveF f x (op.toL2 u x))
      ∂(TauCeti.riemannianVolume I S)

/-- Definitional characterization of `energyFunctional`. -/
theorem energyFunctional_def (op : EllipticHeatKernelOperator I S) (a : S → ℝ)
    (f : S → ℝ → ℝ) (u : op.Energy) :
    energyFunctional op a f u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        ∫ x, ((1 / 2 : ℝ) * a x * (op.toL2 u x) ^ 2 - primitiveF f x (op.toL2 u x))
          ∂(TauCeti.riemannianVolume I S) := by
  rfl

/-- Weak solution of the shifted equation $-H_c u + a u = f(\cdot, u)$: local integrability of
$f(x, \cdot)$, integrability of the kinetic-potential and primitive terms of $\Phi$ across
$\mathscr{E}$, and $\mathrm{HasFDerivAt}\,\Phi\,0\,u$ (Definition `\ref{DefnWeakSolutions}`). -/
def IsWeakSolution (op : EllipticHeatKernelOperator I S) (a : S → ℝ) (f : S → ℝ → ℝ)
    (u : op.Energy) : Prop :=
  (∀ x : S, LocallyIntegrable (f x) volume) ∧
  (∀ v : op.Energy,
    Integrable (fun x ↦ (1 / 2 : ℝ) * a x * (op.toL2 v x) ^ 2)
      (TauCeti.riemannianVolume I S) ∧
    Integrable (fun x ↦ primitiveF f x (op.toL2 v x))
      (TauCeti.riemannianVolume I S)) ∧
  HasFDerivAt (energyFunctional op a f) (0 : op.Energy →L[ℝ] ℝ) u

/-- Definitional characterization of `IsWeakSolution`. -/
theorem isWeakSolution_def (op : EllipticHeatKernelOperator I S) (a : S → ℝ) (f : S → ℝ → ℝ)
    (u : op.Energy) :
    IsWeakSolution op a f u =
      ((∀ x : S, LocallyIntegrable (f x) volume) ∧
      (∀ v : op.Energy,
        Integrable (fun x ↦ (1 / 2 : ℝ) * a x * (op.toL2 v x) ^ 2)
          (TauCeti.riemannianVolume I S) ∧
        Integrable (fun x ↦ primitiveF f x (op.toL2 v x))
          (TauCeti.riemannianVolume I S)) ∧
      HasFDerivAt (energyFunctional op a f) (0 : op.Energy →L[ℝ] ℝ) u) := by
  rfl

/-- Characterization of `IsWeakSolution`. -/
theorem isWeakSolution_iff (op : EllipticHeatKernelOperator I S) (a : S → ℝ)
    (f : S → ℝ → ℝ) (u : op.Energy) :
    IsWeakSolution op a f u ↔
      (∀ x : S, LocallyIntegrable (f x) volume) ∧
      (∀ v : op.Energy,
        Integrable (fun x ↦ (1 / 2 : ℝ) * a x * (op.toL2 v x) ^ 2)
          (TauCeti.riemannianVolume I S) ∧
        Integrable (fun x ↦ primitiveF f x (op.toL2 v x))
          (TauCeti.riemannianVolume I S)) ∧
      HasFDerivAt (energyFunctional op a f) (0 : op.Energy →L[ℝ] ℝ) u := by
  rfl

/-- Every weak solution ensures local integrability of $f(x, \cdot)$ for all $x \in \mathcal{S}$. -/
theorem IsWeakSolution.locallyIntegrable {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    {f : S → ℝ → ℝ} {u : op.Energy} (h : IsWeakSolution op a f u) (x : S) :
    LocallyIntegrable (f x) volume :=
  h.1 x

/-- Every weak solution witnesses Fréchet differentiability of $\Phi$ with derivative $0$ at `u`. -/
theorem IsWeakSolution.hasFDerivAt {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    {f : S → ℝ → ℝ} {u : op.Energy} (h : IsWeakSolution op a f u) :
    HasFDerivAt (energyFunctional op a f) (0 : op.Energy →L[ℝ] ℝ) u :=
  h.2.2

/-- Every weak solution is a point of Fréchet differentiability of $\Phi$. -/
theorem IsWeakSolution.differentiableAt {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    {f : S → ℝ → ℝ} {u : op.Energy} (h : IsWeakSolution op a f u) :
    DifferentiableAt ℝ (energyFunctional op a f) u :=
  h.2.2.differentiableAt

/-- At every weak solution `u`, `fderiv ℝ (energyFunctional op a f) u = 0`. -/
theorem IsWeakSolution.fderiv_eq_zero {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    {f : S → ℝ → ℝ} {u : op.Energy} (h : IsWeakSolution op a f u) :
    fderiv ℝ (energyFunctional op a f) u = 0 :=
  h.2.2.fderiv

/-- Weak solution of the unshifted equation $-H u + a u = f(\cdot, u)$, defined as a critical point
of the energy functional with potential $a - c$ in place of $a$ (following Section 3, since
$-H + a = -H_c + (a - c)$). -/
def IsWeakSolutionUnshifted (op : EllipticHeatKernelOperator I S) (a : S → ℝ) (f : S → ℝ → ℝ)
    (u : op.Energy) : Prop :=
  IsWeakSolution op (fun x ↦ a x - op.shift) f u

/-- Definitional characterization of `IsWeakSolutionUnshifted`. -/
theorem isWeakSolutionUnshifted_def (op : EllipticHeatKernelOperator I S) (a : S → ℝ)
    (f : S → ℝ → ℝ) (u : op.Energy) :
    IsWeakSolutionUnshifted op a f u = IsWeakSolution op (fun x ↦ a x - op.shift) f u := by
  rfl

/-- Characterization of `IsWeakSolutionUnshifted`. -/
@[simp, grind =] theorem isWeakSolutionUnshifted_iff (op : EllipticHeatKernelOperator I S)
    (a : S → ℝ) (f : S → ℝ → ℝ) (u : op.Energy) :
    IsWeakSolutionUnshifted op a f u ↔ IsWeakSolution op (fun x ↦ a x - op.shift) f u := by
  rfl

end EnergyDefs

section Assumptions

variable {S : Type*} [TopologicalSpace S]

/-- Literal **Assumption (A)** from Subsection 3.3 (`main.tex:954-966`): $f \in C^1$ in $z$
(jointly continuous in $(x, z)$ together with $\partial_z f$), polynomial growth of exponent
$\ell > 2$, uniform $f(x, z) = o(z)$ as $z \to 0$, $F \ge 0$, and Ambrosetti–Rabinowitz inequality
$\gamma F(x, z) \le z f(x, z)$ for $|z| \ge k$. Note that this literal statement allows $f \equiv 0$
(see `SatisfiesAssumptionARepaired` and `README.md`, `## Formalization Notes`). -/
def SatisfiesAssumptionA (f : S → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry f) ∧
  (∀ x : S, Differentiable ℝ (f x)) ∧
  Continuous (fun p : S × ℝ ↦ deriv (f p.1) p.2) ∧
  (∃ ℓ : ℝ, 2 < ℓ ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) ∧
    (∀ (x : S) (z : ℝ), |deriv (f x) z| ≤ C * (1 + |z| ^ (ℓ - 2)))) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|) ∧
  (∀ (x : S) (z : ℝ), 0 ≤ primitiveF f x z) ∧
  (∃ k : ℝ, 0 < k ∧ ∃ γ : ℝ, 2 < γ ∧
    ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)

/-- Definitional characterization of `SatisfiesAssumptionA`. -/
theorem satisfiesAssumptionA_def (f : S → ℝ → ℝ) :
    SatisfiesAssumptionA f =
      (Continuous (Function.uncurry f) ∧
      (∀ x : S, Differentiable ℝ (f x)) ∧
      Continuous (fun p : S × ℝ ↦ deriv (f p.1) p.2) ∧
      (∃ ℓ : ℝ, 2 < ℓ ∧ ∃ C : ℝ, 0 ≤ C ∧
        (∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) ∧
        (∀ (x : S) (z : ℝ), |deriv (f x) z| ≤ C * (1 + |z| ^ (ℓ - 2)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|) ∧
      (∀ (x : S) (z : ℝ), 0 ≤ primitiveF f x z) ∧
      (∃ k : ℝ, 0 < k ∧ ∃ γ : ℝ, 2 < γ ∧
        ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)) := by
  rfl

/-- Repaired **Assumption (A)** adding the uniform positivity $\inf_{x \in \mathcal{S}}
\min(F(x, k), F(x, -k)) > 0$ required to derive the global superquadratic lower bound
$F(x, z) \ge c_1 |z|^\gamma - c_2$ ($c_1 > 0$) and exclude the degenerate case $f \equiv 0$. -/
def SatisfiesAssumptionARepaired (f : S → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry f) ∧
  (∀ x : S, Differentiable ℝ (f x)) ∧
  Continuous (fun p : S × ℝ ↦ deriv (f p.1) p.2) ∧
  (∃ ℓ : ℝ, 2 < ℓ ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) ∧
    (∀ (x : S) (z : ℝ), |deriv (f x) z| ≤ C * (1 + |z| ^ (ℓ - 2)))) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|) ∧
  (∀ (x : S) (z : ℝ), 0 ≤ primitiveF f x z) ∧
  (∃ k : ℝ, 0 < k ∧ ∃ γ : ℝ, 2 < γ ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : S, c₀ ≤ primitiveF f x k ∧ c₀ ≤ primitiveF f x (-k)) ∧
    ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)

/-- Definitional characterization of `SatisfiesAssumptionARepaired`. -/
theorem satisfiesAssumptionARepaired_def (f : S → ℝ → ℝ) :
    SatisfiesAssumptionARepaired f =
      (Continuous (Function.uncurry f) ∧
      (∀ x : S, Differentiable ℝ (f x)) ∧
      Continuous (fun p : S × ℝ ↦ deriv (f p.1) p.2) ∧
      (∃ ℓ : ℝ, 2 < ℓ ∧ ∃ C : ℝ, 0 ≤ C ∧
        (∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) ∧
        (∀ (x : S) (z : ℝ), |deriv (f x) z| ≤ C * (1 + |z| ^ (ℓ - 2)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|) ∧
      (∀ (x : S) (z : ℝ), 0 ≤ primitiveF f x z) ∧
      (∃ k : ℝ, 0 < k ∧ ∃ γ : ℝ, 2 < γ ∧
        (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : S, c₀ ≤ primitiveF f x k ∧ c₀ ≤ primitiveF f x (-k)) ∧
        ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)) := by
  rfl

/-- Repaired Assumption (A) implies literal Assumption (A). -/
theorem SatisfiesAssumptionARepaired.toAssumptionA {f : S → ℝ → ℝ}
    (hf : SatisfiesAssumptionARepaired f) : SatisfiesAssumptionA f := by
  rcases hf with ⟨h1, h2, h3, h4, h5, h6, k, hk, γ, hγ, _, har⟩
  exact ⟨h1, h2, h3, h4, h5, h6, k, hk, γ, hγ, har⟩

end Assumptions

end Papers.arxiv_2202_09628
