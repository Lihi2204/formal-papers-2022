module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions for the Ultrahyperbolic Equation and Timelike Asymptotics

Core mathematical definitions and basic identities for the ultrahyperbolic equation
$(\Delta_t - \Delta_x + m^2) u = f$ on $\mathbb{R}^d \times \mathbb{R}^n$ ($d, n \ge 1$, $m > 0$)
with Schwartz source $f \in \mathcal{S}(\mathbb{R}^{d+n})$.

## Main declarations

- `SpaceVec`, `TimeVec`, `SpacetimeVec`, `unitSphereMeasure`: canonical Euclidean spaces
  $\mathbb{R}^d$, $\mathbb{R}^n$, $\mathbb{R}^d \times \mathbb{R}^n$ and surface measure on
  $S^{n-1}$.
- `ultrahyperbolicOp`, `ultrahyperbolicOp_cexp_planeWave`: the ultrahyperbolic operator
  $(\Delta_t - \Delta_x + m^2) u$ and its action on plane waves.
- `paperFourierTransform`, `paperInvFourierTransform`, `spatialFourierTransform`: the spacetime
  and spatial Fourier transforms with the paper's sign and $(2\pi)^{-d-n}$ normalizations.
- `massShell`, `shellPoint`, `sphericalDensity`, `IsSchwartzOnMassShell`,
  `IsZeroInfiniteOrderOnBall`: the mass shell $\Sigma_m = \{\|\xi\|^2 + m^2 - \|\tau\|^2 = 0\}$,
  the Schwartz class $\mathcal{S}(\Sigma_m)$, and the boundary-vanishing class
  $\mathcal{S}(B^d \times S^{n-1})$.
- `pvTruncated`, `pvIntegral`, `pvIntegral1D`, `schwartzFunctional`: Cauchy principal value
  integrals and weighted $C^k$ Schwartz functionals $|F|_{k,p}$.
- `particularIntegrand`, `particularSolution`, `homogeneousSolution`, `ultrahyperbolicSolution`:
  the principal-value particular solution $u^f$, the shell-layer homogeneous solution $u^a$, and
  $u = u^f + u^a$.
- `asymptoticCoeffPlus`, `asymptoticCoeffMinus`, `HasTimelikeAsymptotics`: the asymptotic
  amplitudes $U_\pm(\theta, w)$ and the timelike asymptotic property along $(s\theta, s w)$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`):
  - `\label{eqn}`: `ultrahyperbolicOp`
  - `\label{ampl}`: `HasTimelikeAsymptotics`
  - `\label{hatu}`, `\label{uaint}`: `massShell`,
    `sphericalDensity`, `IsSchwartzOnMassShell`, `IsZeroInfiniteOrderOnBall`,
    `particularSolution`, `homogeneousSolution`, `ultrahyperbolicSolution`
  - `\label{Upm}`: `asymptoticCoeffPlus`, `asymptoticCoeffMinus`
  - `\label{vpint-general}`, `\label{Fkp}`: `pvTruncated`, `pvIntegral`, `pvIntegral1D`,
    `schwartzFunctional`

## Formalization notes

None in the definitions below; see `Papers/arxiv_2210_17413/README.md` under
`## Formalization Notes` for minor typographical notes in intermediate displays of `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Gradient InnerProductSpace Laplacian RealInnerProductSpace
open scoped SchwartzMap

section SpacesAndMeasures

/-- Spatial Euclidean space $\mathbb{R}^d$. -/
abbrev SpaceVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Temporal Euclidean space $\mathbb{R}^n$. -/
abbrev TimeVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Spacetime product $\mathbb{R}^d \times \mathbb{R}^n$. -/
abbrev SpacetimeVec (d n : ℕ) := SpaceVec d × TimeVec n

/-- Canonical surface measure $dS_\sigma$ on the unit sphere $S^{n-1} \subset \mathbb{R}^n$
induced by Lebesgue measure (for $n = 1$, this assigns weight $1$ to each point $\pm 1 \in S^0$). -/
noncomputable def unitSphereMeasure (n : ℕ) : Measure (sphere (0 : TimeVec n) 1) :=
  (volume : Measure (TimeVec n)).toSphere

lemma unitSphereMeasure_def (n : ℕ) :
    unitSphereMeasure n = (volume : Measure (TimeVec n)).toSphere := rfl

end SpacesAndMeasures

section DifferentialOperator

/-- The ultrahyperbolic differential operator $(\Delta_t - \Delta_x + m^2) u$ on
$\mathbb{R}^d \times \mathbb{R}^n$. -/
noncomputable def ultrahyperbolicOp {d n : ℕ} (m : ℝ) (u : SpacetimeVec d n → ℂ)
    (p : SpacetimeVec d n) : ℂ :=
  (Δ (fun t : TimeVec n ↦ u (p.1, t)) p.2) -
    (Δ (fun x : SpaceVec d ↦ u (x, p.2)) p.1) + ((m ^ 2 : ℝ) : ℂ) * u p

lemma ultrahyperbolicOp_def {d n : ℕ} (m : ℝ) (u : SpacetimeVec d n → ℂ) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m u p =
      (Δ (fun t : TimeVec n ↦ u (p.1, t)) p.2) -
        (Δ (fun x : SpaceVec d ↦ u (x, p.2)) p.1) + ((m ^ 2 : ℝ) : ℂ) * u p := rfl

@[simp]
lemma ultrahyperbolicOp_zero {d n : ℕ} (m : ℝ) :
    ultrahyperbolicOp (d := d) (n := n) m 0 = 0 := by
  ext p
  simp [ultrahyperbolicOp_def]

lemma ultrahyperbolicOp_add {d n : ℕ} (m : ℝ) {u v : SpacetimeVec d n → ℂ}
    {p : SpacetimeVec d n} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ultrahyperbolicOp m (u + v) p = ultrahyperbolicOp m u p + ultrahyperbolicOp m v p := by
  have hut : ContDiffAt ℝ 2 (fun t : TimeVec n ↦ u (p.1, t)) p.2 :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hvt : ContDiffAt ℝ 2 (fun t : TimeVec n ↦ v (p.1, t)) p.2 :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hux : ContDiffAt ℝ 2 (fun x : SpaceVec d ↦ u (x, p.2)) p.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hvx : ContDiffAt ℝ 2 (fun x : SpaceVec d ↦ v (x, p.2)) p.1 :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  simp only [ultrahyperbolicOp_def, Pi.add_apply]
  change (Δ ((fun t : TimeVec n ↦ u (p.1, t)) + (fun t : TimeVec n ↦ v (p.1, t))) p.2) -
      (Δ ((fun x : SpaceVec d ↦ u (x, p.2)) + (fun x : SpaceVec d ↦ v (x, p.2))) p.1) +
      ((m ^ 2 : ℝ) : ℂ) * (u p + v p) = _
  rw [ContDiffAt.laplacian_add hut hvt, ContDiffAt.laplacian_add hux hvx]
  ring

lemma ultrahyperbolicOp_smul {d n : ℕ} (m : ℝ) (c : ℂ) {u : SpacetimeVec d n → ℂ}
    {p : SpacetimeVec d n} (hu : ContDiff ℝ 2 u) :
    ultrahyperbolicOp m (c • u) p = c * ultrahyperbolicOp m u p := by
  have hut : ContDiffAt ℝ 2 (fun t : TimeVec n ↦ u (p.1, t)) p.2 :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hux : ContDiffAt ℝ 2 (fun x : SpaceVec d ↦ u (x, p.2)) p.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  simp only [ultrahyperbolicOp_def, Pi.smul_apply, smul_eq_mul]
  change (Δ (c • fun t : TimeVec n ↦ u (p.1, t)) p.2) -
      (Δ (c • fun x : SpaceVec d ↦ u (x, p.2)) p.1) + ((m ^ 2 : ℝ) : ℂ) * (c * u p) = _
  rw [InnerProductSpace.laplacian_smul c hut, InnerProductSpace.laplacian_smul c hux]
  simp only [smul_eq_mul]
  ring

/-- Action of the Laplacian on a complex exponential plane wave
$x \mapsto e^{i \alpha \langle x, v \rangle}$. -/
lemma laplacian_cexp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : ℝ) (v x : E) :
    Δ (fun y : E ↦ Complex.exp (Complex.I * ((α * ⟪y, v⟫_ℝ : ℝ) : ℂ))) x =
      -((α ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * ⟪x, v⟫_ℝ : ℝ) : ℂ)) := by
  set φ : E → ℂ := fun y ↦ Complex.exp (Complex.I * ((α * ⟪y, v⟫_ℝ : ℝ) : ℂ))
  have hlin : ∀ y : E,
      HasFDerivAt (fun z : E ↦ Complex.I * ((α * ⟪z, v⟫_ℝ : ℝ) : ℂ))
        ((Complex.I * (α : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ v))) y := by
    intro y
    have h0 : HasFDerivAt (fun z : E ↦ ⟪z, v⟫_ℝ) (innerSL ℝ v) y := by
      simpa [real_inner_comm] using (innerSL ℝ v).hasFDerivAt (x := y)
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y h0).const_smul (Complex.I * (α : ℂ))
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [mul_assoc])
    ext w
    simp [mul_assoc]
  have hφ_deriv : ∀ y : E,
      HasFDerivAt φ
        (φ y • ((Complex.I * (α : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ v)))) y := by
    intro y
    simpa [φ, mul_comm] using (hlin y).cexp
  have hφ_fderiv : fderiv ℝ φ = fun y ↦
      φ y • ((Complex.I * (α : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ v))) := by
    ext y w
    rw [(hφ_deriv y).fderiv]
  have hφ_diff2 : DifferentiableAt ℝ (fderiv ℝ φ) x := by
    rw [hφ_fderiv]
    exact ((hφ_deriv x).differentiableAt).smul_const _
  set b := stdOrthonormalBasis ℝ E
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hφ_diff2]
  have hterm : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ φ y (b i)) x (b i) =
      -(((α ^ 2 * ⟪b i, v⟫_ℝ ^ 2 : ℝ) : ℂ)) * φ x := by
    intro i
    have hfun : (fun y ↦ fderiv ℝ φ y (b i)) =
        (Complex.I * (α : ℂ) * ((⟪b i, v⟫_ℝ : ℝ) : ℂ)) • φ := by
      ext y
      rw [hφ_fderiv]
      simp [real_inner_comm, smul_eq_mul]
      ring
    rw [hfun]
    have hd := (hφ_deriv x).const_smul (Complex.I * (α : ℂ) * ((⟪b i, v⟫_ℝ : ℝ) : ℂ))
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
      Function.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply]
    rw [real_inner_comm (b i) v]
    calc (Complex.I * (α : ℂ) * ((⟪b i, v⟫_ℝ : ℝ) : ℂ)) *
          (φ x * (Complex.I * (α : ℂ) * ((⟪b i, v⟫_ℝ : ℝ) : ℂ)))
        = (Complex.I * Complex.I) * ((α : ℂ) ^ 2 * ((⟪b i, v⟫_ℝ : ℝ) : ℂ) ^ 2) * φ x := by ring
      _ = -(((α ^ 2 * ⟪b i, v⟫_ℝ ^ 2 : ℝ) : ℂ)) * φ x := by
          rw [Complex.I_mul_I]
          push_cast
          ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum]
  have hsum : ∑ i, ⟪b i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right v
  rw [hsum]

/-- The plane wave $(x, t) \mapsto e^{i(\langle x, \xi \rangle - \langle t, \tau \rangle)}$ is an
eigenfunction of $\Delta_t - \Delta_x + m^2$ with eigenvalue $\|\xi\|^2 + m^2 - \|\tau\|^2$. -/
theorem ultrahyperbolicOp_cexp_planeWave {d n : ℕ} (m : ℝ)
    (ξ : SpaceVec d) (τ : TimeVec n) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m
      (fun q : SpacetimeVec d n ↦
        Complex.exp (Complex.I * ((⟪q.1, ξ⟫_ℝ - ⟪q.2, τ⟫_ℝ : ℝ) : ℂ))) p =
      (((‖ξ‖ ^ 2 + m ^ 2 - ‖τ‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((⟪p.1, ξ⟫_ℝ - ⟪p.2, τ⟫_ℝ : ℝ) : ℂ)) := by
  have hsplit : ∀ (x : SpaceVec d) (t : TimeVec n),
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ - ⟪t, τ⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((1 * ⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((-1) * ⟪t, τ⟫_ℝ : ℝ) : ℂ)) := by
    intro x t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ultrahyperbolicOp_def]
  have ht_fun : (fun t : TimeVec n ↦
      Complex.exp (Complex.I * ((⟪p.1, ξ⟫_ℝ - ⟪t, τ⟫_ℝ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((1 * ⟪p.1, ξ⟫_ℝ : ℝ) : ℂ)) •
        (fun t : TimeVec n ↦ Complex.exp (Complex.I * (((-1) * ⟪t, τ⟫_ℝ : ℝ) : ℂ))) := by
    ext t
    exact hsplit p.1 t
  have hx_fun : (fun x : SpaceVec d ↦
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ - ⟪p.2, τ⟫_ℝ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (((-1) * ⟪p.2, τ⟫_ℝ : ℝ) : ℂ)) •
        (fun x : SpaceVec d ↦ Complex.exp (Complex.I * ((1 * ⟪x, ξ⟫_ℝ : ℝ) : ℂ))) := by
    ext x
    rw [hsplit x p.2]
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [ht_fun, hx_fun]
  have ht_cd : ContDiffAt ℝ 2
      (fun t : TimeVec n ↦ Complex.exp (Complex.I * (((-1) * ⟪t, τ⟫_ℝ : ℝ) : ℂ))) p.2 := by
    have h0 : ContDiff ℝ 2 (fun t : TimeVec n ↦ (-1 : ℝ) * ⟪t, τ⟫_ℝ) := by
      have h1 : ContDiff ℝ 2 (fun t : TimeVec n ↦ (innerSL ℝ τ) t) := (innerSL ℝ τ).contDiff
      simpa [real_inner_comm] using h1.const_smul (-1 : ℝ)
    exact (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).comp h0
      |>.contDiffAt
  have hx_cd : ContDiffAt ℝ 2
      (fun x : SpaceVec d ↦ Complex.exp (Complex.I * ((1 * ⟪x, ξ⟫_ℝ : ℝ) : ℂ))) p.1 := by
    have h0 : ContDiff ℝ 2 (fun x : SpaceVec d ↦ (1 : ℝ) * ⟪x, ξ⟫_ℝ) := by
      have h1 : ContDiff ℝ 2 (fun x : SpaceVec d ↦ (innerSL ℝ ξ) x) := (innerSL ℝ ξ).contDiff
      simpa [real_inner_comm] using h1.const_smul (1 : ℝ)
    exact (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).comp h0
      |>.contDiffAt
  rw [InnerProductSpace.laplacian_smul _ ht_cd, InnerProductSpace.laplacian_smul _ hx_cd,
    laplacian_cexp_inner (-1) τ p.2, laplacian_cexp_inner 1 ξ p.1]
  simp only [smul_eq_mul, one_pow, neg_one_sq, one_mul, hsplit p.1 p.2]
  push_cast
  ring

end DifferentialOperator

section FourierTransforms

/-- The spacetime Fourier transform with the paper's Lorentzian phase sign:
$\hat v(\xi, \tau) = \int_{\mathbb{R}^d \times \mathbb{R}^n}
e^{i(-\langle x, \xi \rangle + \langle t, \tau \rangle)} v(x, t)\,dx\,dt$. -/
noncomputable def paperFourierTransform {d n : ℕ} (v : SpacetimeVec d n → ℂ)
    (q : SpacetimeVec d n) : ℂ :=
  ∫ p : SpacetimeVec d n,
    Complex.exp (Complex.I * ((-⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) * v p

/-- The spacetime inverse Fourier transform:
$\check w(x, t) = (2\pi)^{-d-n} \int_{\mathbb{R}^d \times \mathbb{R}^n}
e^{i(\langle x, \xi \rangle - \langle t, \tau \rangle)} w(\xi, \tau)\,d\xi\,d\tau$. -/
noncomputable def paperInvFourierTransform {d n : ℕ} (w : SpacetimeVec d n → ℂ)
    (p : SpacetimeVec d n) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
    ∫ q : SpacetimeVec d n,
      Complex.exp (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) * w q

/-- Spatial Fourier transform
$\hat v(\xi) = \int_{\mathbb{R}^d} e^{-i\langle x, \xi \rangle} v(x)\,dx$. -/
noncomputable def spatialFourierTransform {d : ℕ} (v : SpaceVec d → ℂ) (ξ : SpaceVec d) : ℂ :=
  ∫ x : SpaceVec d, Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * v x

lemma paperFourierTransform_def {d n : ℕ} (v : SpacetimeVec d n → ℂ) (q : SpacetimeVec d n) :
    paperFourierTransform v q =
      ∫ p : SpacetimeVec d n,
        Complex.exp (Complex.I * ((-⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) * v p := rfl

lemma paperInvFourierTransform_def {d n : ℕ} (w : SpacetimeVec d n → ℂ) (p : SpacetimeVec d n) :
    paperInvFourierTransform w p =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
        ∫ q : SpacetimeVec d n,
          Complex.exp (Complex.I * ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ : ℝ) : ℂ)) * w q := rfl

lemma spatialFourierTransform_def {d : ℕ} (v : SpaceVec d → ℂ) (ξ : SpaceVec d) :
    spatialFourierTransform v ξ =
      ∫ x : SpaceVec d, Complex.exp (-Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * v x := rfl

end FourierTransforms

section MassShellAndBoundaryClasses

/-- The mass shell $\Sigma_m = \{(\xi, \tau) \in \mathbb{R}^d \times \mathbb{R}^n \mid
\|\xi\|^2 + m^2 - \|\tau\|^2 = 0\}$. -/
def massShell (d n : ℕ) (m : ℝ) : Set (SpacetimeVec d n) :=
  {q | ‖q.1‖ ^ 2 + m ^ 2 - ‖q.2‖ ^ 2 = 0}

lemma massShell_def (d n : ℕ) (m : ℝ) :
    massShell d n m = {q : SpacetimeVec d n | ‖q.1‖ ^ 2 + m ^ 2 - ‖q.2‖ ^ 2 = 0} := rfl

lemma mem_massShell_iff {d n : ℕ} (m : ℝ) (q : SpacetimeVec d n) :
    q ∈ massShell d n m ↔ ‖q.1‖ ^ 2 + m ^ 2 - ‖q.2‖ ^ 2 = 0 := Iff.rfl

/-- Point $(\xi, \sigma \sqrt{\|\xi\|^2 + m^2}) \in \Sigma_m$ above $(\xi, \sigma) \in
\mathbb{R}^d \times S^{n-1}$. -/
noncomputable def shellPoint {d n : ℕ} (m : ℝ) (ξ : SpaceVec d)
    (σ : sphere (0 : TimeVec n) 1) : SpacetimeVec d n :=
  (ξ, Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) • (σ : TimeVec n))

lemma shellPoint_def {d n : ℕ} (m : ℝ) (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) :
    shellPoint m ξ σ = (ξ, Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) • (σ : TimeVec n)) := rfl

lemma shellPoint_mem_massShell {d n : ℕ} (m : ℝ) (ξ : SpaceVec d)
    (σ : sphere (0 : TimeVec n) 1) :
    shellPoint m ξ σ ∈ massShell d n m := by
  simp only [massShell, shellPoint, mem_ofPred_eq, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Spherical density $A(\xi, \sigma) = \frac{1}{2}(\|\xi\|^2 + m^2)^{n/2 - 1}
a(\xi, \sigma\sqrt{\|\xi\|^2 + m^2})$ on $\mathbb{R}^d \times S^{n-1}$. -/
noncomputable def sphericalDensity {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) : ℂ :=
  (1 / 2 : ℂ) * ((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1) * a (shellPoint m ξ σ)

lemma sphericalDensity_def {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) :
    sphericalDensity m a ξ σ =
      (1 / 2 : ℂ) * ((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1) *
        a (shellPoint m ξ σ) := rfl

/-- The Schwartz class $\mathcal{S}(\Sigma_m)$ of densities $a$ on $\Sigma_m$ whose
spherical density $A(\xi, \sigma)$ extends to a Schwartz function on
$\mathbb{R}^d \times \mathbb{R}^n$. -/
def IsSchwartzOnMassShell {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ) : Prop :=
  ∃ A : 𝓢(SpacetimeVec d n, ℂ),
    ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
      A (ξ, (σ : TimeVec n)) = sphericalDensity m a ξ σ

lemma isSchwartzOnMassShell_iff {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ) :
    IsSchwartzOnMassShell m a ↔
      ∃ A : 𝓢(SpacetimeVec d n, ℂ),
        ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
          A (ξ, (σ : TimeVec n)) = sphericalDensity m a ξ σ := Iff.rfl

/-- The space $\mathcal{S}(B^d \times S^{n-1})$ of functions $U$ on $B^d \times S^{n-1}$
coinciding on $B^d \times S^{n-1}$ with a smooth function on $\mathbb{R}^d \times \mathbb{R}^n$
supported in $\overline{B^d} \times \mathbb{R}^n$
(vanishing to infinite order at $\partial B^d$). -/
def IsZeroInfiniteOrderOnBall (d n : ℕ)
    (U : SpaceVec d × (sphere (0 : TimeVec n) 1) → ℂ) : Prop :=
  ∃ Utilde : SpacetimeVec d n → ℂ,
    ContDiff ℝ ∞ Utilde ∧
      Function.support Utilde ⊆ closedBall (0 : SpaceVec d) 1 ×ˢ univ ∧
      ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
        Utilde (θ.1, w.1) = U (θ.1, w)

lemma isZeroInfiniteOrderOnBall_iff (d n : ℕ)
    (U : SpaceVec d × (sphere (0 : TimeVec n) 1) → ℂ) :
    IsZeroInfiniteOrderOnBall d n U ↔
      ∃ Utilde : SpacetimeVec d n → ℂ,
        ContDiff ℝ ∞ Utilde ∧
          Function.support Utilde ⊆ closedBall (0 : SpaceVec d) 1 ×ˢ univ ∧
          ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
            Utilde (θ.1, w.1) = U (θ.1, w) := Iff.rfl

end MassShellAndBoundaryClasses

section PrincipalValueAndSolutions

/-- Truncated singular integral $\int_{|x_n| > \varepsilon} \frac{1}{x_n} F(x)\,dx$ on
$E' \times \mathbb{R}$. -/
noncomputable def pvTruncated {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : E' × ℝ → ℂ) (ε : ℝ) : ℂ :=
  ∫ p in {p : E' × ℝ | ε < |p.2|}, ((p.2 : ℂ))⁻¹ * F p

lemma pvTruncated_def {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : E' × ℝ → ℂ) (ε : ℝ) :
    pvTruncated F ε = ∫ p in {p : E' × ℝ | ε < |p.2|}, ((p.2 : ℂ))⁻¹ * F p := rfl

/-- Cauchy principal value $\mathrm{v.p.} \int_{E' \times \mathbb{R}} \frac{1}{x_n} F(x)\,dx$. -/
noncomputable def pvIntegral {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : E' × ℝ → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (pvTruncated F)

lemma pvIntegral_def {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : E' × ℝ → ℂ) :
    pvIntegral F = limUnder (𝓝[>] (0 : ℝ)) (pvTruncated F) := rfl

/-- One-dimensional Cauchy principal value
$\mathrm{v.p.} \int_{\mathbb{R}} \frac{1}{z} F(z)\,dz$. -/
noncomputable def pvIntegral1D (F : ℝ → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * F z)

lemma pvIntegral1D_def (F : ℝ → ℂ) :
    pvIntegral1D F =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * F z) := rfl

/-- Weighted $C^k$ seminorm functional $|F|_{k, p} = \sup_{j \le k,\, x} (1 + \|x\|)^p
\|D^j F(x)\|$. -/
noncomputable def schwartzFunctional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k p : ℕ) (F : E → ℂ) : ℝ :=
  ⨆ (j : Fin (k + 1)) (x : E), (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j.1 F x‖

lemma schwartzFunctional_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k p : ℕ) (F : E → ℂ) :
    schwartzFunctional k p F =
      ⨆ (j : Fin (k + 1)) (x : E), (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j.1 F x‖ := rfl

/-- Smooth factor $e^{i(\langle x,\xi\rangle - \langle t,\sigma\rangle \rho\sqrt{\xi^2+m^2})}
F(\xi, \sigma, \rho)$ in the principal-value representation of $u^f$. -/
noncomputable def particularIntegrand {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (p : SpacetimeVec d n) (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) (ρ : ℝ) : ℂ :=
  Complex.exp
      (Complex.I *
        ((⟪p.1, ξ⟫_ℝ - ⟪p.2, (σ : TimeVec n)⟫_ℝ * ρ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
    (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
    paperFourierTransform f (ξ, (ρ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) • (σ : TimeVec n)) *
    (((ρ ^ (n - 1) : ℝ) : ℂ) / ((1 + ρ : ℝ) : ℂ))

lemma particularIntegrand_def {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (p : SpacetimeVec d n) (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) (ρ : ℝ) :
    particularIntegrand m f p ξ σ ρ =
      Complex.exp
          (Complex.I *
            ((⟪p.1, ξ⟫_ℝ -
                ⟪p.2, (σ : TimeVec n)⟫_ℝ * ρ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
        (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
        paperFourierTransform f (ξ, (ρ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) • (σ : TimeVec n)) *
        (((ρ ^ (n - 1) : ℝ) : ℂ) / ((1 + ρ : ℝ) : ℂ)) := rfl

/-- Particular inhomogeneous solution $u^f(x, t)$ defined by Cauchy principal value
at $\rho = 1$. -/
noncomputable def particularSolution {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (p : SpacetimeVec d n) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
    limUnder (𝓝[>] (0 : ℝ))
      (fun ε ↦
        ∫ q in ((univ : Set (SpaceVec d)) ×ˢ (univ : Set (sphere (0 : TimeVec n) 1))) ×ˢ
            {ρ : ℝ | 0 < ρ ∧ ε < |1 - ρ|},
          (((1 - q.2 : ℝ) : ℂ))⁻¹ * particularIntegrand m f p q.1.1 q.1.2 q.2
            ∂((volume.prod (unitSphereMeasure n)).prod volume))

lemma particularSolution_def {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (p : SpacetimeVec d n) :
    particularSolution m f p =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
        limUnder (𝓝[>] (0 : ℝ))
          (fun ε ↦
            ∫ q in ((univ : Set (SpaceVec d)) ×ˢ (univ : Set (sphere (0 : TimeVec n) 1))) ×ˢ
                {ρ : ℝ | 0 < ρ ∧ ε < |1 - ρ|},
              (((1 - q.2 : ℝ) : ℂ))⁻¹ * particularIntegrand m f p q.1.1 q.1.2 q.2
                ∂((volume.prod (unitSphereMeasure n)).prod volume)) := rfl

/-- Homogeneous solution $u^a(x, t)$ generated by a mass-shell density
$a \in \mathcal{S}(\Sigma_m)$. -/
noncomputable def homogeneousSolution {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ)
    (p : SpacetimeVec d n) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
    ∫ q : SpaceVec d × (sphere (0 : TimeVec n) 1),
      Complex.exp
          (Complex.I *
            ((⟪p.1, q.1⟫_ℝ - ⟪p.2, (q.2 : TimeVec n)⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
        sphericalDensity m a q.1 q.2 ∂(volume.prod (unitSphereMeasure n))

lemma homogeneousSolution_def {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ)
    (p : SpacetimeVec d n) :
    homogeneousSolution m a p =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
        ∫ q : SpaceVec d × (sphere (0 : TimeVec n) 1),
          Complex.exp
              (Complex.I *
                ((⟪p.1, q.1⟫_ℝ -
                    ⟪p.2, (q.2 : TimeVec n)⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
            sphericalDensity m a q.1 q.2 ∂(volume.prod (unitSphereMeasure n)) := rfl

/-- Total solution $u = u^f + u^a$ to $(\Delta_t - \Delta_x + m^2) u = f$. -/
noncomputable def ultrahyperbolicSolution {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (p : SpacetimeVec d n) : ℂ :=
  particularSolution m f p + homogeneousSolution m a p

lemma ultrahyperbolicSolution_def {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (p : SpacetimeVec d n) :
    ultrahyperbolicSolution m f a p = particularSolution m f p + homogeneousSolution m a p := rfl

end PrincipalValueAndSolutions

section AsymptoticCoefficients

/-- Forward timelike asymptotic amplitude $U_+(\theta, w)$ from Theorem 1. -/
noncomputable def asymptoticCoeffPlus {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) : ℂ :=
  (Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) /
      ((4 * Real.pi * m : ℝ) : ℂ)) *
    (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) ^
      (((d : ℂ) + (n : ℂ) - 1) / 2)) *
    (a ((-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
          (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) -
      Complex.I * (Real.pi : ℂ) *
        paperFourierTransform f
          ((-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
            (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)))

lemma asymptoticCoeffPlus_def {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffPlus m f a θ w =
      (Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) /
          ((4 * Real.pi * m : ℝ) : ℂ)) *
        (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) ^
          (((d : ℂ) + (n : ℂ) - 1) / 2)) *
        (a ((-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
              (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) -
          Complex.I * (Real.pi : ℂ) *
            paperFourierTransform f
              ((-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
                (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n))) := rfl

/-- Backward timelike asymptotic amplitude $U_-(θ, w)$ from Theorem 1. -/
noncomputable def asymptoticCoeffMinus {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) : ℂ :=
  (Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) /
      ((4 * Real.pi * m : ℝ) : ℂ)) *
    (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) ^
      (((d : ℂ) + (n : ℂ) - 1) / 2)) *
    (a ((m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
          (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) +
      Complex.I * (Real.pi : ℂ) *
        paperFourierTransform f
          ((m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
            (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)))

lemma asymptoticCoeffMinus_def {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffMinus m f a θ w =
      (Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) /
          ((4 * Real.pi * m : ℝ) : ℂ)) *
        (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) ^
          (((d : ℂ) + (n : ℂ) - 1) / 2)) *
        (a ((m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
              (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) +
          Complex.I * (Real.pi : ℂ) *
            paperFourierTransform f
              ((m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
                (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n))) := rfl

/-- Timelike asymptotic expansion property along $(s\theta, s w)$ as $s \to +\infty$ for
$(\theta, w) \in B^d \times S^{n-1}$. -/
def HasTimelikeAsymptotics {d n : ℕ} (m : ℝ) (u : SpacetimeVec d n → ℂ)
    (U_plus U_minus : SpaceVec d × (sphere (0 : TimeVec n) 1) → ℂ) : Prop :=
  ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
    (fun s : ℝ ↦
      u (s • θ.1, s • (w : TimeVec n)) -
        ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
          (U_plus (θ.1, w) *
              Complex.exp (Complex.I * ((s * m * Real.sqrt (1 - ‖θ.1‖ ^ 2) : ℝ) : ℂ)) +
            U_minus (θ.1, w) *
              Complex.exp (-Complex.I * ((s * m * Real.sqrt (1 - ‖θ.1‖ ^ 2) : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2)))

lemma hasTimelikeAsymptotics_iff {d n : ℕ} (m : ℝ) (u : SpacetimeVec d n → ℂ)
    (U_plus U_minus : SpaceVec d × (sphere (0 : TimeVec n) 1) → ℂ) :
    HasTimelikeAsymptotics m u U_plus U_minus ↔
      ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
        (fun s : ℝ ↦
          u (s • θ.1, s • (w : TimeVec n)) -
            ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
              (U_plus (θ.1, w) *
                  Complex.exp (Complex.I * ((s * m * Real.sqrt (1 - ‖θ.1‖ ^ 2) : ℝ) : ℂ)) +
                U_minus (θ.1, w) *
                  Complex.exp (-Complex.I * ((s * m * Real.sqrt (1 - ‖θ.1‖ ^ 2) : ℝ) : ℂ))))
          =O[atTop] (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := Iff.rfl

end AsymptoticCoefficients

end Papers.arxiv_2210_17413
