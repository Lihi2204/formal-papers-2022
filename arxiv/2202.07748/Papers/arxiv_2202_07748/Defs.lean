module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.LocalDependence

/-!
# Definitions for Coupled Nonlinear-Diffusion PDE--ODE Travelling Waves

Core definitions and hypothesis predicates for Mitra, Hughes, Sonner, Eberl, and Dockery,
*Travelling waves in a PDE--ODE coupled system with nonlinear diffusion* (`arXiv:2202.07748`):

1. **Standing assumptions `(P1)-(P2)` and parameter regime**: `DiffusionAssump`,
   `SourceBaseAssump`, `SourceAssump`, `ParameterRegime`.
2. **Auxiliary quantities**: `cumulRecip` ($F$), `gFunc` ($g = \mathrm{id} + \lambda F$), `sM`
   ($f^{-1}(\lambda)$), `sMinusInf` ($s_{-\infty}$), `ell` ($\ell$), `sLowerStar` ($s_*$),
   `sUpperStar` ($s^*$), `gIntegral` ($\mathcal{G}$), `phiFunc` ($\Phi$), `phiInv` ($\Phi^{-1}$),
   and the Kirchhoff transform `kirchhoff` ($\Psi_D$).
3. **PDE, travelling-wave, and phase-plane formulations**: `IsPDETravellingWave`, `IsReducedTW`,
   `phaseRect` ($\mathfrak{R}$), `dExt`, `fExt`, `ellExt`, `geField`, and `mMap` ($\mathfrak{M}$).

## Main declarations

* `Papers.arxiv_2202_07748.DiffusionAssump`, `Papers.arxiv_2202_07748.SourceBaseAssump`,
  `Papers.arxiv_2202_07748.SourceAssump`, `Papers.arxiv_2202_07748.ParameterRegime`
* `Papers.arxiv_2202_07748.cumulRecip`, `Papers.arxiv_2202_07748.gFunc`,
  `Papers.arxiv_2202_07748.sM`, `Papers.arxiv_2202_07748.sMinusInf`,
  `Papers.arxiv_2202_07748.ell`, `Papers.arxiv_2202_07748.sLowerStar`,
  `Papers.arxiv_2202_07748.sUpperStar`, `Papers.arxiv_2202_07748.gIntegral`
* `Papers.arxiv_2202_07748.phiFunc`, `Papers.arxiv_2202_07748.phiInv`,
  `Papers.arxiv_2202_07748.kirchhoff`
* `Papers.arxiv_2202_07748.IsPDETravellingWave`, `Papers.arxiv_2202_07748.IsReducedTW`,
  `Papers.arxiv_2202_07748.phaseRect`, `Papers.arxiv_2202_07748.geField`,
  `Papers.arxiv_2202_07748.mMap`

## Source correspondence

- `ms.tex`:
  - , : `DiffusionAssump`, `SourceBaseAssump`, `SourceAssump`.
  - , , : `IsPDETravellingWave`.
  - , , , : `cumulRecip`,
    `gFunc`, `sMinusInf`, `IsReducedTW`.
  - , : `ParameterRegime`, `gIntegral`.
  - , , : `ell`, `geField`,
    `sLowerStar`, `sUpperStar`.
  - , : `mMap`, `phiFunc`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Standing Assumptions `(P1)`, `(P2)`, and Parameter Regime -/

/-- Assumption `(P1)` on the degenerate-singular diffusion coefficient `D : [0, 1) → [0, ∞)`
with degeneracy exponent `a > 1` at `0` and blow-up exponent `b > 1` at `1`. -/
def DiffusionAssump (D : ℝ → ℝ) (a b : ℝ) : Prop :=
  1 < a ∧ 1 < b ∧ (∀ m ∈ Ico (0 : ℝ) 1, 0 ≤ D m) ∧ MonotoneOn D (Ico 0 1) ∧
    ContDiffOn ℝ 1 D (Ico 0 1) ∧
    (∃ L₀ : ℝ, 0 < L₀ ∧ Tendsto (fun m ↦ D m / m ^ a) (𝓝[>] 0) (𝓝 L₀)) ∧
    (∃ L₁ : ℝ, 0 < L₁ ∧ Tendsto (fun m ↦ (1 - m) ^ b * D m) (𝓝[<] 1) (𝓝 L₁))

/-- Defining equality for `DiffusionAssump`. -/
theorem diffusionAssump_def (D : ℝ → ℝ) (a b : ℝ) :
    DiffusionAssump D a b =
      (1 < a ∧ 1 < b ∧ (∀ m ∈ Ico (0 : ℝ) 1, 0 ≤ D m) ∧ MonotoneOn D (Ico 0 1) ∧
        ContDiffOn ℝ 1 D (Ico 0 1) ∧
        (∃ L₀ : ℝ, 0 < L₀ ∧ Tendsto (fun m ↦ D m / m ^ a) (𝓝[>] 0) (𝓝 L₀)) ∧
        (∃ L₁ : ℝ, 0 < L₁ ∧ Tendsto (fun m ↦ (1 - m) ^ b * D m) (𝓝[<] 1) (𝓝 L₁))) := by
  rfl

@[simp]
theorem diffusionAssump_iff {D : ℝ → ℝ} {a b : ℝ} :
    DiffusionAssump D a b ↔
      1 < a ∧ 1 < b ∧ (∀ m ∈ Ico (0 : ℝ) 1, 0 ≤ D m) ∧ MonotoneOn D (Ico 0 1) ∧
        ContDiffOn ℝ 1 D (Ico 0 1) ∧
        (∃ L₀ : ℝ, 0 < L₀ ∧ Tendsto (fun m ↦ D m / m ^ a) (𝓝[>] 0) (𝓝 L₀)) ∧
        (∃ L₁ : ℝ, 0 < L₁ ∧ Tendsto (fun m ↦ (1 - m) ^ b * D m) (𝓝[<] 1) (𝓝 L₁)) := by
  rfl

/-- Base part of Assumption `(P2)` on the source function `f : [0, 1] → [0, 1]` with
half-saturation-like slope parameter `κ ∈ (0, 1]`, excluding `λ < f(1)` so non-existence
statements for `λ ≥ 1` remain non-vacuous. -/
def SourceBaseAssump (f : ℝ → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ κ ≤ 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ 1) ∧
    StrictMonoOn f (Icc 0 1) ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧
    f 0 = 0 ∧ HasDerivWithinAt f (1 / κ) (Ici 0) 0

/-- Defining equality for `SourceBaseAssump`. -/
theorem sourceBaseAssump_def (f : ℝ → ℝ) (κ : ℝ) :
    SourceBaseAssump f κ =
      (0 < κ ∧ κ ≤ 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ 1) ∧
        StrictMonoOn f (Icc 0 1) ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧
        f 0 = 0 ∧ HasDerivWithinAt f (1 / κ) (Ici 0) 0) := by
  rfl

@[simp]
theorem sourceBaseAssump_iff {f : ℝ → ℝ} {κ : ℝ} :
    SourceBaseAssump f κ ↔
      0 < κ ∧ κ ≤ 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ 1) ∧
        StrictMonoOn f (Icc 0 1) ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧
        f 0 = 0 ∧ HasDerivWithinAt f (1 / κ) (Ici 0) 0 := by
  rfl

/-- Full Assumption `(P2)` on the source function `f : [0, 1] → [0, 1]` together with
`0 < λ < f(1)`. -/
def SourceAssump (f : ℝ → ℝ) (κ lam : ℝ) : Prop :=
  SourceBaseAssump f κ ∧ 0 < lam ∧ lam < f 1

/-- Defining equality for `SourceAssump`. -/
theorem sourceAssump_def (f : ℝ → ℝ) (κ lam : ℝ) :
    SourceAssump f κ lam = (SourceBaseAssump f κ ∧ 0 < lam ∧ lam < f 1) := by
  rfl

@[simp]
theorem sourceAssump_iff {f : ℝ → ℝ} {κ lam : ℝ} :
    SourceAssump f κ lam ↔ SourceBaseAssump f κ ∧ 0 < lam ∧ lam < f 1 := by
  rfl

/-! ## 2. Auxiliary Quantities: `F`, `g`, `s_M`, `s_{-∞}`, `ℓ`, `s_*`, `s^*`, `𝒢`, `Φ`, `Ψ_D` -/

/-- The auxiliary antiderivative $F(s) = \int_s^1 \frac{d\varrho}{f(\varrho)}$ on `(0, 1]`. -/
noncomputable def cumulRecip (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ ρ in s..1, (f ρ)⁻¹

/-- Defining equality for `cumulRecip`. -/
theorem cumulRecip_def (f : ℝ → ℝ) :
    cumulRecip f = fun s ↦ ∫ ρ in s..1, (f ρ)⁻¹ := by
  rfl

@[simp]
theorem cumulRecip_apply (f : ℝ → ℝ) (s : ℝ) :
    cumulRecip f s = ∫ ρ in s..1, (f ρ)⁻¹ := by
  rfl

/-- The function $g(s) = s + \lambda F(s)$. -/
noncomputable def gFunc (f : ℝ → ℝ) (lam s : ℝ) : ℝ :=
  s + lam * cumulRecip f s

/-- Defining equality for `gFunc`. -/
theorem gFunc_def (f : ℝ → ℝ) (lam : ℝ) :
    gFunc f lam = fun s ↦ s + lam * cumulRecip f s := by
  rfl

@[simp]
theorem gFunc_apply (f : ℝ → ℝ) (lam s : ℝ) :
    gFunc f lam s = s + lam * cumulRecip f s := by
  rfl

/-- The interior point $s_{\mathrm{M}} = f^{-1}(\lambda) \in (0, 1)$ minimizing $g$. -/
noncomputable def sM (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sSup {s ∈ Icc (0 : ℝ) 1 | f s ≤ lam}

/-- Defining equality for `sM`. -/
theorem sM_def (f : ℝ → ℝ) (lam : ℝ) :
    sM f lam = sSup {s ∈ Icc (0 : ℝ) 1 | f s ≤ lam} := by
  rfl

/-- The left equilibrium substrate coordinate $s_{-\infty} \in (0, 1)$ solving
$s_{-\infty} + \lambda F(s_{-\infty}) = 1$. -/
noncomputable def sMinusInf (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sInf {s ∈ Ioc (0 : ℝ) (sM f lam) | gFunc f lam s ≤ 1}

/-- Defining equality for `sMinusInf`. -/
theorem sMinusInf_def (f : ℝ → ℝ) (lam : ℝ) :
    sMinusInf f lam = sInf {s ∈ Ioc (0 : ℝ) (sM f lam) | gFunc f lam s ≤ 1} := by
  rfl

/-- Parameter regime condition requiring $\gamma, \lambda \in (0, 1)$ and
$g(f^{-1}(\lambda)) < 1 - \gamma$. -/
def ParameterRegime (f : ℝ → ℝ) (lam γ : ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ 0 < γ ∧ γ < 1 ∧ gFunc f lam (sM f lam) < 1 - γ

/-- Defining equality for `ParameterRegime`. -/
theorem parameterRegime_def (f : ℝ → ℝ) (lam γ : ℝ) :
    ParameterRegime f lam γ =
      (0 < lam ∧ lam < 1 ∧ 0 < γ ∧ γ < 1 ∧ gFunc f lam (sM f lam) < 1 - γ) := by
  rfl

@[simp]
theorem parameterRegime_iff {f : ℝ → ℝ} {lam γ : ℝ} :
    ParameterRegime f lam γ ↔
      0 < lam ∧ lam < 1 ∧ 0 < γ ∧ γ < 1 ∧ gFunc f lam (sM f lam) < 1 - γ := by
  rfl

/-- The nullcline $\ell(s; \lambda, \gamma) = \gamma^{-1}[(1 - s) - \lambda F(s)]$. -/
noncomputable def ell (f : ℝ → ℝ) (lam γ s : ℝ) : ℝ :=
  γ⁻¹ * ((1 - s) - lam * cumulRecip f s)

/-- Defining equality for `ell`. -/
theorem ell_def (f : ℝ → ℝ) (lam γ : ℝ) :
    ell f lam γ = fun s ↦ γ⁻¹ * ((1 - s) - lam * cumulRecip f s) := by
  rfl

@[simp]
theorem ell_apply (f : ℝ → ℝ) (lam γ s : ℝ) :
    ell f lam γ s = γ⁻¹ * ((1 - s) - lam * cumulRecip f s) := by
  rfl

/-- Lower intersection $s_* \in (s_{-\infty}, s_{\mathrm{M}})$ of the nullcline $\ell(s) = 1$. -/
noncomputable def sLowerStar (f : ℝ → ℝ) (lam γ : ℝ) : ℝ :=
  sInf {s ∈ Ioc (0 : ℝ) (sM f lam) | 1 ≤ ell f lam γ s}

/-- Defining equality for `sLowerStar`. -/
theorem sLowerStar_def (f : ℝ → ℝ) (lam γ : ℝ) :
    sLowerStar f lam γ = sInf {s ∈ Ioc (0 : ℝ) (sM f lam) | 1 ≤ ell f lam γ s} := by
  rfl

/-- Upper intersection $s^* \in (s_{\mathrm{M}}, 1)$ of the nullcline $\ell(s) = 1$. -/
noncomputable def sUpperStar (f : ℝ → ℝ) (lam γ : ℝ) : ℝ :=
  sSup {s ∈ Ico (sM f lam) 1 | 1 ≤ ell f lam γ s}

/-- Defining equality for `sUpperStar`. -/
theorem sUpperStar_def (f : ℝ → ℝ) (lam γ : ℝ) :
    sUpperStar f lam γ = sSup {s ∈ Ico (sM f lam) 1 | 1 ≤ ell f lam γ s} := by
  rfl

/-- The integral functional
$\mathcal{G}(s) = \int_s^1 (\varrho + \lambda F(\varrho) - (1 - \gamma))
\frac{d\varrho}{f(\varrho)}$. -/
noncomputable def gIntegral (f : ℝ → ℝ) (lam γ s : ℝ) : ℝ :=
  ∫ ρ in s..1, (ρ + lam * cumulRecip f ρ - (1 - γ)) / f ρ

/-- Defining equality for `gIntegral`. -/
theorem gIntegral_def (f : ℝ → ℝ) (lam γ : ℝ) :
    gIntegral f lam γ =
      fun s ↦ ∫ ρ in s..1, (ρ + lam * cumulRecip f ρ - (1 - γ)) / f ρ := by
  rfl

@[simp]
theorem gIntegral_apply (f : ℝ → ℝ) (lam γ s : ℝ) :
    gIntegral f lam γ s = ∫ ρ in s..1, (ρ + lam * cumulRecip f ρ - (1 - γ)) / f ρ := by
  rfl

/-- The strictly convex potential $\Phi(m) = \int_0^m \varrho\, D(\varrho)\, d\varrho$. -/
noncomputable def phiFunc (D : ℝ → ℝ) (m : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..m, ρ * D ρ

/-- Defining equality for `phiFunc`. -/
theorem phiFunc_def (D : ℝ → ℝ) :
    phiFunc D = fun m ↦ ∫ ρ in (0 : ℝ)..m, ρ * D ρ := by
  rfl

@[simp]
theorem phiFunc_apply (D : ℝ → ℝ) (m : ℝ) :
    phiFunc D m = ∫ ρ in (0 : ℝ)..m, ρ * D ρ := by
  rfl

/-- Right-inverse of $\Phi$ on $[0, \infty)$ taking values in $[0, 1)$. -/
noncomputable def phiInv (D : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {m ∈ Ico (0 : ℝ) 1 | phiFunc D m ≤ y}

/-- Defining equality for `phiInv`. -/
theorem phiInv_def (D : ℝ → ℝ) :
    phiInv D = fun y ↦ sSup {m ∈ Ico (0 : ℝ) 1 | phiFunc D m ≤ y} := by
  rfl

/-- Kirchhoff transform $\Psi_D(m) = \int_0^m D(\varrho)\, d\varrho$, whose derivative is
$D(m) \frac{dm}{d\xi}$. -/
noncomputable def kirchhoff (D : ℝ → ℝ) (m : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..m, D ρ

/-- Defining equality for `kirchhoff`. -/
theorem kirchhoff_def (D : ℝ → ℝ) :
    kirchhoff D = fun m ↦ ∫ ρ in (0 : ℝ)..m, D ρ := by
  rfl

@[simp]
theorem kirchhoff_apply (D : ℝ → ℝ) (m : ℝ) :
    kirchhoff D m = ∫ ρ in (0 : ℝ)..m, D ρ := by
  rfl

/-! ## 3. Travelling-Wave Systems and Phase-Plane Extensions -/

/-- A travelling-wave solution `(M, S)` of the original PDE--ODE system with wave speed `v > 0`,
satisfying the ODE system in the travelling-wave coordinate `ξ = x - v t` on `(-∞, 0)` (with `M`
and the diffusive flux `D(M) M'` differentiable on `(-∞, 0)` and `D(M) M' ∈ C(ℝ)` across the
sharp front at `ξ = 0`) together with the boundary conditions at `ξ = -∞` and `ξ ≥ 0`. -/
def IsPDETravellingWave (D f : ℝ → ℝ) (lam γ v : ℝ) (M S : ℝ → ℝ) : Prop :=
  0 < v ∧
    (∀ ξ : ℝ, M ξ ∈ Ico (0 : ℝ) 1 ∧ S ξ ∈ Icc (0 : ℝ) 1) ∧
    Continuous M ∧ ContDiff ℝ 1 (fun ξ ↦ kirchhoff D (M ξ)) ∧ ContDiff ℝ 1 S ∧
    (∀ ξ < 0, -v * deriv M ξ =
        deriv (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ + (f (S ξ) - lam) * M ξ) ∧
    (∀ ξ < 0, DifferentiableAt ℝ M ξ) ∧
    (∀ ξ < 0, DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ) ∧
    (∀ ξ : ℝ, v * deriv S ξ = γ * f (S ξ) * M ξ) ∧
    Tendsto M atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) ξ) atBot (𝓝 0) ∧
    (∀ ξ ≥ 0, M ξ = 0 ∧ S ξ = 1) ∧ IntegrableOn M (Iic 0)

/-- Defining equality for `IsPDETravellingWave`. -/
theorem isPDETravellingWave_def (D f : ℝ → ℝ) (lam γ v : ℝ) (M S : ℝ → ℝ) :
    IsPDETravellingWave D f lam γ v M S =
      (0 < v ∧ (∀ ξ : ℝ, M ξ ∈ Ico (0 : ℝ) 1 ∧ S ξ ∈ Icc (0 : ℝ) 1) ∧
        Continuous M ∧ ContDiff ℝ 1 (fun ξ ↦ kirchhoff D (M ξ)) ∧ ContDiff ℝ 1 S ∧
        (∀ ξ < 0, -v * deriv M ξ =
          deriv (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ + (f (S ξ) - lam) * M ξ) ∧
        (∀ ξ < 0, DifferentiableAt ℝ M ξ) ∧
        (∀ ξ < 0, DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ) ∧
        (∀ ξ : ℝ, v * deriv S ξ = γ * f (S ξ) * M ξ) ∧
        Tendsto M atBot (𝓝 0) ∧
        Tendsto (fun ξ ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) ξ) atBot (𝓝 0) ∧
        (∀ ξ ≥ 0, M ξ = 0 ∧ S ξ = 1) ∧ IntegrableOn M (Iic 0)) := by
  rfl

/-- A reduced travelling-wave solution `(M, S)` of the autonomous dynamical system `(2.11)` with
boundary conditions `(2.12)` and regularity `D(M) dM/dξ ∈ C(ℝ)` (expressed via the Kirchhoff
transform `kirchhoff D ∘ M ∈ C^1(ℝ)`) and `S ∈ C^1(ℝ)`. -/
def IsReducedTW (D f : ℝ → ℝ) (lam γ v sInf : ℝ) (M S : ℝ → ℝ) : Prop :=
  0 < v ∧
    (∀ ξ : ℝ, M ξ ∈ Ico (0 : ℝ) 1 ∧ S ξ ∈ Icc sInf 1) ∧
    Continuous M ∧ ContDiff ℝ 1 (fun ξ ↦ kirchhoff D (M ξ)) ∧ ContDiff ℝ 1 S ∧
    (∀ ξ < 0, M ξ ∈ Ioo 0 1 ∧ S ξ ∈ Ioo sInf 1 ∧
      HasDerivAt M ((v / (γ * D (M ξ))) * ((1 - S ξ - lam * cumulRecip f (S ξ)) - γ * M ξ)) ξ) ∧
    (∀ ξ : ℝ, v * deriv S ξ = γ * f (S ξ) * M ξ) ∧
    Tendsto M atBot (𝓝 0) ∧ Tendsto S atBot (𝓝 sInf) ∧
    (∀ ξ ≥ 0, M ξ = 0 ∧ S ξ = 1)

/-- Defining equality for `IsReducedTW`. -/
theorem isReducedTW_def (D f : ℝ → ℝ) (lam γ v sInf : ℝ) (M S : ℝ → ℝ) :
    IsReducedTW D f lam γ v sInf M S =
      (0 < v ∧ (∀ ξ : ℝ, M ξ ∈ Ico (0 : ℝ) 1 ∧ S ξ ∈ Icc sInf 1) ∧
        Continuous M ∧ ContDiff ℝ 1 (fun ξ ↦ kirchhoff D (M ξ)) ∧ ContDiff ℝ 1 S ∧
        (∀ ξ < 0, M ξ ∈ Ioo 0 1 ∧ S ξ ∈ Ioo sInf 1 ∧
          HasDerivAt M
            ((v / (γ * D (M ξ))) * ((1 - S ξ - lam * cumulRecip f (S ξ)) - γ * M ξ)) ξ) ∧
        (∀ ξ : ℝ, v * deriv S ξ = γ * f (S ξ) * M ξ) ∧
        Tendsto M atBot (𝓝 0) ∧ Tendsto S atBot (𝓝 sInf) ∧
        (∀ ξ ≥ 0, M ξ = 0 ∧ S ξ = 1)) := by
  rfl

/-- Phase-plane rectangle $\mathfrak{R} = [0, 1) \times [s_{-\infty}, 1]$. -/
def phaseRect (sInf : ℝ) : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ Icc sInf 1

/-- Defining equality for `phaseRect`. -/
theorem phaseRect_def (sInf : ℝ) :
    phaseRect sInf = Ico (0 : ℝ) 1 ×ˢ Icc sInf 1 := by
  rfl

@[simp]
theorem mem_phaseRect_iff {sInf : ℝ} {p : ℝ × ℝ} :
    p ∈ phaseRect sInf ↔ p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc sInf 1 := by
  rfl

/-- Smooth `C^1` extension of `D` to `(-∞, 1)` obtained by extending `D(m) = 0` for `m ≤ 0`. -/
noncomputable def dExt (D : ℝ → ℝ) (m : ℝ) : ℝ :=
  if m ≤ 0 then 0 else D m

/-- Defining equality for `dExt`. -/
theorem dExt_def (D : ℝ → ℝ) :
    dExt D = fun m ↦ if m ≤ 0 then 0 else D m := by
  rfl

@[simp]
theorem dExt_of_le_zero (D : ℝ → ℝ) {m : ℝ} (hm : m ≤ 0) : dExt D m = 0 := by
  rw [dExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

@[simp]
theorem dExt_of_pos (D : ℝ → ℝ) {m : ℝ} (hm : 0 < m) : dExt D m = D m := by
  rw [dExt_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hm (not_lt_of_ge h)

/-- Smooth `C^1` positive extension of `f` to `(0, ∞)` using `arctan` above `s = 1`. -/
noncomputable def fExt (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 1 then f s else f 1 + derivWithin f (Icc 0 1) 1 * Real.arctan (s - 1)

/-- Defining equality for `fExt`. -/
theorem fExt_def (f : ℝ → ℝ) :
    fExt f = fun s ↦
      if s ≤ 1 then f s else f 1 + derivWithin f (Icc 0 1) 1 * Real.arctan (s - 1) := by
  rfl

@[simp]
theorem fExt_of_le_one (f : ℝ → ℝ) {s : ℝ} (hs : s ≤ 1) : fExt f s = f s := by
  rw [fExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

@[simp]
theorem fExt_of_one_lt (f : ℝ → ℝ) {s : ℝ} (hs : 1 < s) :
    fExt f s = f 1 + derivWithin f (Icc 0 1) 1 * Real.arctan (s - 1) := by
  rw [fExt_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt_of_ge h)

/-- Extended cumulative reciprocal $\int_s^1 \frac{d\varrho}{f_{\mathrm{ext}}(\varrho)}$ on
`(0, ∞)`. -/
noncomputable def cumulRecipExt (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ ρ in s..1, (fExt f ρ)⁻¹

/-- Defining equality for `cumulRecipExt`. -/
theorem cumulRecipExt_def (f : ℝ → ℝ) :
    cumulRecipExt f = fun s ↦ ∫ ρ in s..1, (fExt f ρ)⁻¹ := by
  rfl

@[simp]
theorem cumulRecipExt_apply (f : ℝ → ℝ) (s : ℝ) :
    cumulRecipExt f s = ∫ ρ in s..1, (fExt f ρ)⁻¹ := by
  rfl

/-- Extended nullcline $\ell_{\mathrm{ext}}(s) = \gamma^{-1}[(1 - s) - \lambda F_{\mathrm{ext}}(s)]$
on `(0, ∞)`. -/
noncomputable def ellExt (f : ℝ → ℝ) (lam γ s : ℝ) : ℝ :=
  γ⁻¹ * ((1 - s) - lam * cumulRecipExt f s)

/-- Defining equality for `ellExt`. -/
theorem ellExt_def (f : ℝ → ℝ) (lam γ : ℝ) :
    ellExt f lam γ = fun s ↦ γ⁻¹ * ((1 - s) - lam * cumulRecipExt f s) := by
  rfl

@[simp]
theorem ellExt_apply (f : ℝ → ℝ) (lam γ s : ℝ) :
    ellExt f lam γ s = γ⁻¹ * ((1 - s) - lam * cumulRecipExt f s) := by
  rfl

/-- Vector field of the desingularized autonomous phase-plane system `(3.5)`:
$dM/d\tau = v[\ell(S) - M]$, $dS/d\tau = (\gamma / v) f(S) M D(M)$. -/
noncomputable def geField (D f : ℝ → ℝ) (lam γ v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (v * (ellExt f lam γ p.2 - p.1), (γ / v) * fExt f p.2 * p.1 * dExt D p.1)

/-- Defining equality for `geField`. -/
theorem geField_def (D f : ℝ → ℝ) (lam γ v : ℝ) :
    geField D f lam γ v = fun p ↦
      (v * (ellExt f lam γ p.2 - p.1), (γ / v) * fExt f p.2 * p.1 * dExt D p.1) := by
  rfl

@[simp]
theorem geField_apply (D f : ℝ → ℝ) (lam γ v : ℝ) (m s : ℝ) :
    geField D f lam γ v (m, s) =
      (v * (ellExt f lam γ s - m), (γ / v) * fExt f s * m * dExt D m) := by
  rfl

/-- The $\mathfrak{M}$-mapping associated to a phase-plane orbit `(M, S)` on a time domain `J`:
$\mathfrak{M}(s) = M(\tau)$ if there exists $\tau \in J$ with `(M(τ), S(τ)) ∈ \mathfrak{R}` and
`S(τ) = s`, and `0` otherwise. -/
noncomputable def mMap (sInf : ℝ) (J : Set ℝ) (orb : ℝ → ℝ × ℝ) (s : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ τ ∈ J, orb τ ∈ phaseRect sInf ∧ (orb τ).2 = s then
    (orb (Classical.choose h)).1
  else 0

/-- Defining equality for `mMap`. -/
theorem mMap_def (sInf : ℝ) (J : Set ℝ) (orb : ℝ → ℝ × ℝ) (s : ℝ) :
    mMap sInf J orb s =
      let _ := Classical.propDecidable
      if h : ∃ τ ∈ J, orb τ ∈ phaseRect sInf ∧ (orb τ).2 = s then
        (orb (Classical.choose h)).1
      else 0 := by
  rfl

end Papers.arxiv_2202_07748
