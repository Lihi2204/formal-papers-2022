module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niall Bootland, Sahar Borzooei, Victorita Dolean, and Pierre-Henri Tournier, "Numerical assessment
of PML transmission conditions in a domain decomposition method for the Helmholtz equation",
arXiv:2211.06859, https://arxiv.org/abs/2211.06859 (LNCSE Vol. 149, Springer, pp. 445-453, 2024;
DOI 10.1007/978-3-031-50769-4_53). Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Perfectly Matched Layer (PML) Complex Coordinate Stretching and Stretched Laplacian

Formalization of Section 2.1 (`\label{borzooei:subsec_1}`, Eqs. `(4)`–`(6)`) of Bootland,
Borzooei, Dolean, and Tournier, *Numerical assessment of PML transmission conditions in a domain
decomposition method for the Helmholtz equation* (`arXiv:2211.06859`,
`Final_edited.tex`):

1. **Complex stretching factor & PML derivative** (Eq. `(4)`):
   $s(x) = 1 - \frac{i}{\omega} \sigma(x)$, $\frac{\partial}{\partial x_{\mathrm{pml}}} u(x) =
   \frac{1}{s(x)} \frac{\partial u}{\partial x}$, with non-vanishing $s(x) \ne 0$, unit
   reduction $s(x) = 1$ in the physical domain ($x < a$, where $\sigma(x) = 0$), and stretched
   second derivative $\frac{\partial^2}{\partial x_{\mathrm{pml}}^2} u =
   \frac{1}{s} \frac{d}{dx}(\frac{1}{s} \frac{du}{dx})$.
2. **Stretched 1D plane wave & exponential damping** (Section 2.1 prose):
   For the complex stretched coordinate $\tilde{x}(x) = x - \frac{i}{\omega} \int_a^x \sigma(t)dt$,
   the stretched wave $u(x) = e^{\pm i k \tilde{x}(x)}$ solves the 1D PML Helmholtz equation
   $-(\partial_{x_{\mathrm{pml}}}^2 + k^2) u = 0$ identically; for the incoming/outgoing sign
   matching the stretching convention $\tilde{x}' = 1 - (i/\omega)\sigma$, the modulus obeys
   $|e^{-i k \tilde{x}(x)}| = \exp(-(k/\omega)\int_a^x \sigma(t)\,dt)$ (exponential decay when
   $\sigma > 0$, $k, \omega > 0$) while $|e^{+i k \tilde{x}(x)}| = \exp(+(k/\omega)\int_a^x
   \sigma(t)\,dt)$ (exponential growth — contrasting the time-harmonic sign convention of Eq. `(4)`
   with Eq. `(2)`).
3. **Three PML absorption profiles** (Eq. `(5)`):
   $\sigma_{-1}(x) = \frac{1}{a^* - x}$, $\sigma_{-2}(x) = \frac{2}{(a^* - x)^2}$, and
   $\sigma_2(x) = \alpha (a^* - x)^2$ (with $\alpha = 30$ in the paper's simulations), together with
   their exact positivity on $(a, a^*)$, exact antiderivatives / integrated absorption on $[a, x]$
   for $x \in (a, a^*)$, and the sharp contrast between **unbounded** ($\int_a^{a^*} \sigma =
   \infty$ for $\sigma_{-1}$ and $\sigma_{-2}$, yielding vanishing modulus at $x \to (a^*)^-$) and
   **bounded** ($\int_a^{a^*} \sigma_2 = \alpha (a^* - a)^3 / 3 < \infty$, yielding strictly
   positive residual amplitude at $x = a^*$).
4. **3D stretched PML Laplacian** (Eq. `(6)`):
   $\Delta_{\mathrm{pml}} u = \partial_{x_{\mathrm{pml}}}^2 u + \partial_{y_{\mathrm{pml}}}^2 u +
   \partial_{z_{\mathrm{pml}}}^2 u$ on `EuclideanSpace ℝ (Fin 3)`, reducing identically to the
   standard Euclidean Laplacian $\Delta u$ on the physical region where all three absorption
   profiles vanish.

## Main declarations

- **Stretching factor & 1D PML derivatives**: `HelmholtzPML.pmlStretchFactor`,
  `HelmholtzPML.pmlStretchFactor_ne_zero`, `HelmholtzPML.pmlStretchFactor_eq_one_of_zero`,
  `HelmholtzPML.IsPMLProfile`, `HelmholtzPML.pmlDeriv1D`, `HelmholtzPML.pmlSecondDeriv1D`,
  `HelmholtzPML.pmlDeriv1D_eq_deriv_of_zero`,
  `HelmholtzPML.pmlSecondDeriv1D_eq_deriv_deriv_of_zero`.
- **Stretched coordinate, exact 1D PML Helmholtz solution & exponential damping**:
  `HelmholtzPML.pmlStretchedCoord`, `HelmholtzPML.hasDerivAt_pmlStretchedCoord`,
  `HelmholtzPML.pmlWave1D`, `HelmholtzPML.pmlSecondDeriv1D_pmlWave1D_add_sq_mul_eq_zero`,
  `HelmholtzPML.norm_pmlWave1D`, `HelmholtzPML.norm_pmlWave1D_neg_lt_one`.
- **Three stretching profiles (Eq. `(5)`) & absorption integrals**: `HelmholtzPML.sigmaNegOne`,
  `HelmholtzPML.sigmaNegTwo`, `HelmholtzPML.sigmaTwo`, `HelmholtzPML.pmlProfileOf`,
  `HelmholtzPML.isPMLProfile_pmlProfileOf`, `HelmholtzPML.sigmaNegOne_pos`,
  `HelmholtzPML.sigmaNegTwo_pos`, `HelmholtzPML.sigmaTwo_pos`,
  `HelmholtzPML.integral_sigmaNegOne`, `HelmholtzPML.integral_sigmaNegTwo`,
  `HelmholtzPML.integral_sigmaTwo`, `HelmholtzPML.tendsto_integral_sigmaNegOne_atTop`,
  `HelmholtzPML.tendsto_integral_sigmaNegTwo_atTop`,
  `HelmholtzPML.tendsto_norm_pmlWave1D_sigmaNegOne_zero`,
  `HelmholtzPML.norm_pmlWave1D_sigmaTwo_pos_at_outer`.
- **3D stretched Laplacian (Eq. `(6)`) & physical-domain reduction**:
  `HelmholtzPML.coordSlice3D`, `HelmholtzPML.pmlLaplacian3D`, `HelmholtzPML.pmlHelmholtzOp3D`,
  `HelmholtzPML.pmlLaplacian3D_eq_laplacian_of_zero`.

## Source correspondence

- `Final_edited.tex`, Section 2.1 (lines 184–211):
  - Eq. `(4)`: `Papers.arxiv_2211_06859.HelmholtzPML.pmlStretchFactor`,
    `Papers.arxiv_2211_06859.HelmholtzPML.IsPMLProfile`,
    `Papers.arxiv_2211_06859.HelmholtzPML.pmlDeriv1D`,
    `Papers.arxiv_2211_06859.HelmholtzPML.pmlSecondDeriv1D`.
  - Eq. `(5)`: `Papers.arxiv_2211_06859.HelmholtzPML.sigmaNegOne`,
    `Papers.arxiv_2211_06859.HelmholtzPML.sigmaNegTwo`,
    `Papers.arxiv_2211_06859.HelmholtzPML.sigmaTwo`, and their positivity and exact absorption
    integral theorems.
  - Eq. `(6)`: `Papers.arxiv_2211_06859.HelmholtzPML.pmlLaplacian3D`,
    `Papers.arxiv_2211_06859.HelmholtzPML.pmlHelmholtzOp3D`,
    `Papers.arxiv_2211_06859.HelmholtzPML.pmlLaplacian3D_eq_laplacian_of_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06859.HelmholtzPML

open Complex Filter InnerProductSpace Laplacian MeasureTheory Real Set Topology
open scoped Interval

/-! ### 1. Complex Stretching Factor and 1D PML Derivatives (Eq. (4)) -/

section PML1D

/-- Complex coordinate-stretching factor $s(x) = 1 - \frac{i}{\omega} \sigma(x)$ from Eq. `(4)`
of `arXiv:2211.06859`. -/
noncomputable def pmlStretchFactor (ω : ℝ) (σ : ℝ → ℝ) (x : ℝ) : ℂ :=
  1 - (Complex.I / (ω : ℂ)) * (σ x : ℂ)

/-- Definitional expansion of `HelmholtzPML.pmlStretchFactor`. -/
theorem pmlStretchFactor_def (ω : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    pmlStretchFactor ω σ x = 1 - (Complex.I / (ω : ℂ)) * (σ x : ℂ) := rfl

/-- Real part of `pmlStretchFactor ω σ x` is identically `1`. -/
@[simp, grind =]
theorem pmlStretchFactor_re (ω : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    (pmlStretchFactor ω σ x).re = 1 := by
  simp [pmlStretchFactor_def, div_eq_mul_inv]

/-- Imaginary part of `pmlStretchFactor ω σ x` equals `-σ(x) / ω`. -/
@[simp, grind =]
theorem pmlStretchFactor_im (ω : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    (pmlStretchFactor ω σ x).im = -(σ x / ω) := by
  have heq : pmlStretchFactor ω σ x = 1 + ((-(σ x / ω) : ℝ) : ℂ) * Complex.I := by
    rw [pmlStretchFactor_def]
    push_cast
    ring
  rw [heq]
  simp

/-- The complex stretching factor `pmlStretchFactor ω σ x` is never zero (since its real part is
`1`). -/
theorem pmlStretchFactor_ne_zero (ω : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    pmlStretchFactor ω σ x ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

/-- In the physical domain where $\sigma(x) = 0$, the stretching factor reduces to `1`. -/
@[simp, grind =]
theorem pmlStretchFactor_eq_one_of_zero (ω : ℝ) {σ : ℝ → ℝ} {x : ℝ} (hσ : σ x = 0) :
    pmlStretchFactor ω σ x = 1 := by
  simp [pmlStretchFactor_def, hσ]

/-- Piecewise PML absorption profile predicate from Eq. `(4)`: $\sigma(x) = 0$ for $x < a$
(physical domain) and $\sigma(x) > 0$ for $a < x < a^*$ (PML layer). -/
def IsPMLProfile (a aStar : ℝ) (σ : ℝ → ℝ) : Prop :=
  (∀ x < a, σ x = 0) ∧ (∀ x, a < x → x < aStar → 0 < σ x)

/-- Definitional expansion of `HelmholtzPML.IsPMLProfile`. -/
theorem isPMLProfile_def (a aStar : ℝ) (σ : ℝ → ℝ) :
    IsPMLProfile a aStar σ ↔
      (∀ x < a, σ x = 0) ∧ (∀ x, a < x → x < aStar → 0 < σ x) := Iff.rfl

/-- Characterization of `HelmholtzPML.IsPMLProfile`. -/
@[simp, grind =]
theorem isPMLProfile_iff (a aStar : ℝ) (σ : ℝ → ℝ) :
    IsPMLProfile a aStar σ ↔
      (∀ x < a, σ x = 0) ∧ (∀ x, a < x → x < aStar → 0 < σ x) := Iff.rfl

/-- Stretched first derivative $\frac{\partial u}{\partial x_{\mathrm{pml}}}(x) =
\frac{1}{1 - \frac{i}{\omega} \sigma(x)} u'(x)$ from Eq. `(4)`. -/
noncomputable def pmlDeriv1D (ω : ℝ) (σ : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (pmlStretchFactor ω σ x)⁻¹ * deriv u x

/-- Definitional expansion of `HelmholtzPML.pmlDeriv1D`. -/
theorem pmlDeriv1D_def (ω : ℝ) (σ : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) :
    pmlDeriv1D ω σ u x = (pmlStretchFactor ω σ x)⁻¹ * deriv u x := rfl

/-- Stretched second derivative $\frac{\partial^2 u}{\partial x_{\mathrm{pml}}^2}(x) =
\frac{\partial}{\partial x_{\mathrm{pml}}}\!\left(\frac{\partial u}{\partial x_{\mathrm{pml}}}
\right)(x)$ from Eq. `(4)` and Eq. `(6)`. -/
noncomputable def pmlSecondDeriv1D (ω : ℝ) (σ : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  pmlDeriv1D ω σ (pmlDeriv1D ω σ u) x

/-- Definitional expansion of `HelmholtzPML.pmlSecondDeriv1D`. -/
theorem pmlSecondDeriv1D_def (ω : ℝ) (σ : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) :
    pmlSecondDeriv1D ω σ u x = pmlDeriv1D ω σ (pmlDeriv1D ω σ u) x := rfl

/-- Wherever $\sigma(x) = 0$, the stretched first derivative coincides with the ordinary derivative
$u'(x)$. -/
theorem pmlDeriv1D_eq_deriv_of_zero (ω : ℝ) {σ : ℝ → ℝ} (u : ℝ → ℂ) {x : ℝ} (hσ : σ x = 0) :
    pmlDeriv1D ω σ u x = deriv u x := by
  simp [pmlDeriv1D_def, hσ]

/-- On an open neighborhood where $\sigma$ vanishes identically (e.g. inside the physical region
$x < a$), the stretched second derivative coincides with $u''(x)$. -/
theorem pmlSecondDeriv1D_eq_deriv_deriv_of_zero (ω : ℝ) {σ : ℝ → ℝ} (u : ℝ → ℂ) {x : ℝ}
    (hσ_nhd : ∀ᶠ y in 𝓝 x, σ y = 0) :
    pmlSecondDeriv1D ω σ u x = deriv (deriv u) x := by
  have h0 : σ x = 0 := hσ_nhd.self_of_nhds
  have heq : pmlDeriv1D ω σ u =ᶠ[𝓝 x] deriv u := by
    filter_upwards [hσ_nhd] with y hy
    exact pmlDeriv1D_eq_deriv_of_zero ω u hy
  rw [pmlSecondDeriv1D_def, pmlDeriv1D_eq_deriv_of_zero ω _ h0, heq.deriv_eq]

end PML1D

/-! ### 2. Complex Stretched Coordinate, Exact 1D PML Waves, and Exponential Damping -/

section PMLWave1D

/-- Complex stretched coordinate $\tilde{x}(x) = x - \frac{i}{\omega} \int_a^x \sigma(t)\,dt$. -/
noncomputable def pmlStretchedCoord (ω a : ℝ) (σ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (x : ℂ) - (Complex.I / (ω : ℂ)) * ((∫ t in a..x, σ t : ℝ) : ℂ)

/-- Definitional expansion of `HelmholtzPML.pmlStretchedCoord`. -/
theorem pmlStretchedCoord_def (ω a : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    pmlStretchedCoord ω a σ x =
      (x : ℂ) - (Complex.I / (ω : ℂ)) * ((∫ t in a..x, σ t : ℝ) : ℂ) := rfl

/-- Fundamental theorem of calculus for `pmlStretchedCoord`: at any point `x` where `σ` is
locally continuous (and integrable on `[a, x]`), $\tilde{x}'(x) = 1 - \frac{i}{\omega} \sigma(x)$.
-/
theorem hasDerivAt_pmlStretchedCoord (ω a : ℝ) {σ : ℝ → ℝ} {x : ℝ}
    (hcont : ∀ᶠ y in 𝓝 x, ContinuousAt σ y)
    (hint : ∀ᶠ y in 𝓝 x, IntervalIntegrable σ volume a y) :
    HasDerivAt (pmlStretchedCoord ω a σ) (pmlStretchFactor ω σ x) x := by
  have hmeas : StronglyMeasurableAtFilter σ (𝓝 x) volume := by
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hcont
    exact ⟨U, hU_open.mem_nhds hxU,
      (ContinuousOn.aestronglyMeasurable (fun y hy ↦ (hU_sub y hy).continuousWithinAt)
        hU_open.measurableSet)⟩
  have hint_deriv : HasDerivAt (fun y ↦ ∫ t in a..y, σ t) (σ x) x :=
    intervalIntegral.integral_hasDerivAt_right hint.self_of_nhds hmeas hcont.self_of_nhds
  have hC : HasDerivAt (fun y : ℝ ↦ ((∫ t in a..y, σ t : ℝ) : ℂ)) ((σ x : ℂ)) x :=
    hint_deriv.ofReal_comp
  have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  exact hid.fun_sub (hC.const_mul (Complex.I / (ω : ℂ)))

/-- Stretched 1D wave $u_\pm(x) = \exp(\pm i k \tilde{x}(x))$ parameterized by sign `s : ℝ`. -/
noncomputable def pmlWave1D (s k ω a : ℝ) (σ : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((s * k : ℝ) : ℂ) * pmlStretchedCoord ω a σ x)

/-- Definitional expansion of `HelmholtzPML.pmlWave1D`. -/
theorem pmlWave1D_def (s k ω a : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    pmlWave1D s k ω a σ x =
      Complex.exp (Complex.I * ((s * k : ℝ) : ℂ) * pmlStretchedCoord ω a σ x) := rfl

/-- Exact stretched first derivative of `pmlWave1D`:
$\partial_{x_{\mathrm{pml}}} e^{i s k \tilde{x}} = i s k \, e^{i s k \tilde{x}}$. -/
theorem pmlDeriv1D_pmlWave1D (s k ω a : ℝ) {σ : ℝ → ℝ} {x : ℝ}
    (hcont : ∀ᶠ y in 𝓝 x, ContinuousAt σ y)
    (hint : ∀ᶠ y in 𝓝 x, IntervalIntegrable σ volume a y) :
    pmlDeriv1D ω σ (pmlWave1D s k ω a σ) x =
      Complex.I * ((s * k : ℝ) : ℂ) * pmlWave1D s k ω a σ x := by
  have hd_coord := hasDerivAt_pmlStretchedCoord ω a hcont hint
  have hd_arg : HasDerivAt (fun y ↦ Complex.I * ((s * k : ℝ) : ℂ) * pmlStretchedCoord ω a σ y)
      (Complex.I * ((s * k : ℝ) : ℂ) * pmlStretchFactor ω σ x) x :=
    hd_coord.const_mul _
  have hd_wave : HasDerivAt (pmlWave1D s k ω a σ)
      (pmlWave1D s k ω a σ x * (Complex.I * ((s * k : ℝ) : ℂ) * pmlStretchFactor ω σ x)) x :=
    hd_arg.cexp
  rw [pmlDeriv1D_def, hd_wave.deriv]
  have hsne : pmlStretchFactor ω σ x ≠ 0 := pmlStretchFactor_ne_zero ω σ x
  field_simp [hsne]

/-- Exact 1D PML Helmholtz equation: for $s^2 = 1$, $u(x) = e^{i s k \tilde{x}(x)}$ solves
$\partial_{x_{\mathrm{pml}}}^2 u + k^2 u = 0$ at every point where $\sigma$ is locally
continuous. -/
theorem pmlSecondDeriv1D_pmlWave1D_add_sq_mul_eq_zero {s : ℝ} (hs : s ^ 2 = 1) (k ω a : ℝ)
    {σ : ℝ → ℝ} {x : ℝ} (hcont : ContinuousOn σ (Set.uIcc a x))
    (hnhd : ∀ᶠ y in 𝓝 x, ContinuousAt σ y) :
    pmlSecondDeriv1D ω σ (pmlWave1D s k ω a σ) x +
      ((k : ℂ) ^ 2) * pmlWave1D s k ω a σ x = 0 := by
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.eventually_nhds_iff.mp hnhd
  have hint_nhd : ∀ᶠ y in 𝓝 x, IntervalIntegrable σ volume a y := by
    have hax : IntervalIntegrable σ volume a x := hcont.intervalIntegrable
    filter_upwards [Metric.ball_mem_nhds x hδ_pos] with y hy
    have hxy : IntervalIntegrable σ volume x y := by
      refine ContinuousOn.intervalIntegrable fun z hz ↦ (hδ_cont ?_).continuousWithinAt
      have hz_dist : dist z x ≤ dist y x := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      exact lt_of_le_of_lt hz_dist hy
    exact hax.trans hxy
  have hfirst_nhd : pmlDeriv1D ω σ (pmlWave1D s k ω a σ) =ᶠ[𝓝 x]
      fun y ↦ (Complex.I * ((s * k : ℝ) : ℂ)) * pmlWave1D s k ω a σ y := by
    filter_upwards [eventually_eventually_nhds.mpr hnhd,
      eventually_eventually_nhds.mpr hint_nhd] with y hy_cont hy_int
    exact pmlDeriv1D_pmlWave1D s k ω a hy_cont hy_int
  have hd_wave : HasDerivAt (pmlWave1D s k ω a σ)
      (pmlWave1D s k ω a σ x * (Complex.I * ((s * k : ℝ) : ℂ) * pmlStretchFactor ω σ x)) x :=
    ((hasDerivAt_pmlStretchedCoord ω a hnhd hint_nhd).const_mul _).cexp
  have hd_first : HasDerivAt (fun y ↦ (Complex.I * ((s * k : ℝ) : ℂ)) * pmlWave1D s k ω a σ y)
      ((Complex.I * ((s * k : ℝ) : ℂ)) *
        (pmlWave1D s k ω a σ x * (Complex.I * ((s * k : ℝ) : ℂ) * pmlStretchFactor ω σ x))) x :=
    hd_wave.const_mul _
  rw [pmlSecondDeriv1D_def, pmlDeriv1D_def, hfirst_nhd.deriv_eq, hd_first.deriv]
  have hsne : pmlStretchFactor ω σ x ≠ 0 := pmlStretchFactor_ne_zero ω σ x
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsC : ((s : ℂ) ^ 2) = 1 := by exact_mod_cast hs
  field_simp [hsne]
  push_cast
  linear_combination
    (((s : ℂ) ^ 2) * ((k : ℂ) ^ 2) * pmlWave1D s k ω a σ x) * hI2 -
    (((k : ℂ) ^ 2) * pmlWave1D s k ω a σ x) * hsC

/-- Exact modulus formula for the stretched 1D wave:
$\|e^{i s k \tilde{x}(x)}\| = \exp\!\left(\frac{s k}{\omega} \int_a^x \sigma(t)\,dt\right)$.
In particular, for $k > 0$, $\omega > 0$, and $\int_a^x \sigma > 0$:
- when $s = -1$ ($e^{-i k \tilde{x}}$, matching the $e^{+i \omega t}$ / Eq. `(4)` convention), the
  wave decays exponentially as $\exp(-(k / \omega) \int_a^x \sigma(t)\,dt) < 1$;
- when $s = +1$ ($e^{+i k \tilde{x}}$, matching Eq. `(2)`), the wave grows exponentially as
  $\exp(+(k / \omega) \int_a^x \sigma(t)\,dt) > 1$. -/
theorem norm_pmlWave1D (s k ω a : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    ‖pmlWave1D s k ω a σ x‖ = Real.exp ((s * k / ω) * ∫ t in a..x, σ t) := by
  rw [pmlWave1D_def, Complex.norm_exp]
  congr 1
  simp only [pmlStretchedCoord_def, mul_sub, Complex.sub_re]
  have h1 : (Complex.I * ((s * k : ℝ) : ℂ) * (x : ℂ)).re = 0 := by
    simp [mul_assoc]
  have h2 : (Complex.I * ((s * k : ℝ) : ℂ) *
      ((Complex.I / (ω : ℂ)) * ((∫ t in a..x, σ t : ℝ) : ℂ))).re =
      -((s * k / ω) * ∫ t in a..x, σ t) := by
    have heq :
        Complex.I * ((s * k : ℝ) : ℂ) *
            ((Complex.I / (ω : ℂ)) * ((∫ t in a..x, σ t : ℝ) : ℂ)) =
          (((-(s * k / ω * ∫ t in a..x, σ t) : ℝ)) : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      calc
        Complex.I * ((s : ℂ) * (k : ℂ)) *
            (Complex.I / (ω : ℂ) * ((∫ t in a..x, σ t : ℝ) : ℂ))
            = (Complex.I * Complex.I) * ((s : ℂ) * (k : ℂ) / (ω : ℂ) *
                ((∫ t in a..x, σ t : ℝ) : ℂ)) := by ring
        _ = -((s : ℂ) * (k : ℂ) / (ω : ℂ) * ((∫ t in a..x, σ t : ℝ) : ℂ)) := by
            rw [hI2]; ring
    rw [heq, Complex.ofReal_re]
  linarith

/-- Exponential damping inside the PML for the $s = -1$ wave $e^{-i k \tilde{x}(x)}$ when
$k > 0$, $\omega > 0$, and $\int_a^x \sigma(t)\,dt > 0$. -/
theorem norm_pmlWave1D_neg_lt_one {k ω a x : ℝ} {σ : ℝ → ℝ} (hk : 0 < k) (hω : 0 < ω)
    (hint_pos : 0 < ∫ t in a..x, σ t) :
    ‖pmlWave1D (-1) k ω a σ x‖ < 1 := by
  rw [norm_pmlWave1D, Real.exp_lt_one_iff]
  have hpos : 0 < (k / ω) * ∫ t in a..x, σ t := mul_pos (div_pos hk hω) hint_pos
  have heq : (-1 * k / ω) * ∫ t in a..x, σ t = -((k / ω) * ∫ t in a..x, σ t) := by ring
  linarith

end PMLWave1D

/-! ### 3. Three PML Stretching Functions (Eq. (5)) and Absorption Integrals -/

section StretchingProfiles

/-- Singular inverse-linear stretching function $\sigma_{-1}(x) = \frac{1}{a^* - x}$ from Eq. `(5)`
of `arXiv:2211.06859`. -/
noncomputable def sigmaNegOne (aStar x : ℝ) : ℝ := 1 / (aStar - x)

/-- Definitional expansion of `HelmholtzPML.sigmaNegOne`. -/
theorem sigmaNegOne_def (aStar x : ℝ) : sigmaNegOne aStar x = 1 / (aStar - x) := rfl

/-- Singular inverse-quadratic stretching function $\sigma_{-2}(x) = \frac{2}{(a^* - x)^2}$ from
Eq. `(5)` of `arXiv:2211.06859`. -/
noncomputable def sigmaNegTwo (aStar x : ℝ) : ℝ := 2 / (aStar - x) ^ 2

/-- Definitional expansion of `HelmholtzPML.sigmaNegTwo`. -/
theorem sigmaNegTwo_def (aStar x : ℝ) : sigmaNegTwo aStar x = 2 / (aStar - x) ^ 2 := rfl

/-- Polynomial quadratic stretching function $\sigma_2(x) = \alpha (a^* - x)^2$ from Eq. `(5)` of
`arXiv:2211.06859` ($\alpha = 30$ in the paper's simulations). -/
def sigmaTwo (α aStar x : ℝ) : ℝ := α * (aStar - x) ^ 2

/-- Definitional expansion of `HelmholtzPML.sigmaTwo`. -/
theorem sigmaTwo_def (α aStar x : ℝ) : sigmaTwo α aStar x = α * (aStar - x) ^ 2 := rfl

/-- Piecewise PML profile supported on $[a, \infty)$ generated by a raw absorption function `f`
(zero for $x < a$, equal to `f x` for $x \ge a$). -/
noncomputable def pmlProfileOf (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then 0 else f x

/-- Definitional expansion of `HelmholtzPML.pmlProfileOf`. -/
theorem pmlProfileOf_def (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pmlProfileOf a f x = if x < a then 0 else f x := rfl

/-- Positivity of `sigmaNegOne aStar x` for $x < a^*$. -/
theorem sigmaNegOne_pos {aStar x : ℝ} (hx : x < aStar) : 0 < sigmaNegOne aStar x :=
  div_pos one_pos (sub_pos.mpr hx)

/-- Positivity of `sigmaNegTwo aStar x` for $x < a^*$. -/
theorem sigmaNegTwo_pos {aStar x : ℝ} (hx : x < aStar) : 0 < sigmaNegTwo aStar x :=
  div_pos two_pos (sq_pos_of_pos (sub_pos.mpr hx))

/-- Positivity of `sigmaTwo α aStar x` for $\alpha > 0$ and $x < a^*$. -/
theorem sigmaTwo_pos {α aStar x : ℝ} (hα : 0 < α) (hx : x < aStar) :
    0 < sigmaTwo α aStar x :=
  mul_pos hα (sq_pos_of_pos (sub_pos.mpr hx))

/-- `pmlProfileOf a f` satisfies `IsPMLProfile a aStar` whenever `f` is positive on `(a, aStar)`.
-/
theorem isPMLProfile_pmlProfileOf {a aStar : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, a < x → x < aStar → 0 < f x) :
    IsPMLProfile a aStar (pmlProfileOf a f) := by
  refine ⟨fun x hx ↦ by simp [pmlProfileOf_def, hx], fun x hax hxa ↦ ?_⟩
  rw [pmlProfileOf_def]
  simp only [not_lt.mpr hax.le, ↓reduceIte]
  exact hf x hax hxa

/-- All three stretching functions in Eq. `(5)` produce valid `IsPMLProfile a aStar` profiles when
$\alpha > 0$. -/
theorem isPMLProfile_three_stretching_functions (a aStar : ℝ) {α : ℝ} (hα : 0 < α) :
    IsPMLProfile a aStar (pmlProfileOf a (sigmaNegOne aStar)) ∧
      IsPMLProfile a aStar (pmlProfileOf a (sigmaNegTwo aStar)) ∧
      IsPMLProfile a aStar (pmlProfileOf a (sigmaTwo α aStar)) :=
  ⟨isPMLProfile_pmlProfileOf fun _ _ hxa ↦ sigmaNegOne_pos hxa,
   isPMLProfile_pmlProfileOf fun _ _ hxa ↦ sigmaNegTwo_pos hxa,
   isPMLProfile_pmlProfileOf fun _ _ hxa ↦ sigmaTwo_pos hα hxa⟩

private lemma hasDerivAt_const_sub_id (aStar t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ aStar - u) (-1) t := by
  simpa using (hasDerivAt_const t aStar).fun_sub (hasDerivAt_id t)

/-- Exact absorption integral of $\sigma_{-1}$ over $[a, x]$ ($a \le x < a^*$):
$\int_a^x \frac{dt}{a^* - t} = \ln\!\left(\frac{a^* - a}{a^* - x}\right)$. -/
theorem integral_sigmaNegOne {a x aStar : ℝ} (hax : a ≤ x) (hxa : x < aStar) :
    ∫ t in a..x, sigmaNegOne aStar t = Real.log ((aStar - a) / (aStar - x)) := by
  have hsub_pos : ∀ t ∈ Set.uIcc a x, 0 < aStar - t := by
    intro t ht
    rw [Set.uIcc_of_le hax] at ht
    linarith [ht.2]
  have hderiv : ∀ t ∈ Set.uIcc a x,
      HasDerivAt (fun u ↦ -Real.log (aStar - u)) (sigmaNegOne aStar t) t := by
    intro t ht
    have hpos := hsub_pos t ht
    have hlog : HasDerivAt (fun u ↦ Real.log (aStar - u)) (-1 / (aStar - t)) t :=
      (hasDerivAt_const_sub_id aStar t).log hpos.ne'
    convert hlog.neg using 1
    rw [sigmaNegOne_def]; ring
  have hint : IntervalIntegrable (sigmaNegOne aStar) volume a x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have hne : aStar - t ≠ 0 := (hsub_pos t ht).ne'
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : 0 < aStar - a := by linarith
  have h2 : 0 < aStar - x := by linarith
  rw [Real.log_div h1.ne' h2.ne']
  ring

/-- Exact absorption integral of $\sigma_{-2}$ over $[a, x]$ ($a \le x < a^*$):
$\int_a^x \frac{2}{(a^* - t)^2}\,dt = \frac{2}{a^* - x} - \frac{2}{a^* - a}$. -/
theorem integral_sigmaNegTwo {a x aStar : ℝ} (hax : a ≤ x) (hxa : x < aStar) :
    ∫ t in a..x, sigmaNegTwo aStar t = 2 / (aStar - x) - 2 / (aStar - a) := by
  have hsub_pos : ∀ t ∈ Set.uIcc a x, 0 < aStar - t := by
    intro t ht
    rw [Set.uIcc_of_le hax] at ht
    linarith [ht.2]
  have hderiv : ∀ t ∈ Set.uIcc a x,
      HasDerivAt (fun u ↦ 2 / (aStar - u)) (sigmaNegTwo aStar t) t := by
    intro t ht
    have hne := (hsub_pos t ht).ne'
    have hinv := (hasDerivAt_const t (2 : ℝ)).fun_div (hasDerivAt_const_sub_id aStar t) hne
    convert hinv using 1
    rw [sigmaNegTwo_def]; ring
  have hint : IntervalIntegrable (sigmaNegTwo aStar) volume a x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have hne : (aStar - t) ^ 2 ≠ 0 := pow_ne_zero 2 (hsub_pos t ht).ne'
    exact (continuousAt_const.div
      ((continuousAt_const.sub continuousAt_id).pow 2) hne).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact absorption integral of $\sigma_2(t) = \alpha (a^* - t)^2$ over $[a, x]$:
$\int_a^x \alpha (a^* - t)^2\,dt = \frac{\alpha}{3}\bigl((a^* - a)^3 - (a^* - x)^3\bigr)$. -/
theorem integral_sigmaTwo (α a x aStar : ℝ) :
    ∫ t in a..x, sigmaTwo α aStar t = α / 3 * ((aStar - a) ^ 3 - (aStar - x) ^ 3) := by
  have hderiv : ∀ t ∈ Set.uIcc a x,
      HasDerivAt (fun u ↦ -(α / 3) * (aStar - u) ^ 3) (sigmaTwo α aStar t) t := by
    intro t _
    have hpow : HasDerivAt (fun u : ℝ ↦ (aStar - u) ^ 3) (3 * (aStar - t) ^ 2 * (-1)) t := by
      simpa using (hasDerivAt_const_sub_id aStar t).fun_pow 3
    convert hpow.const_mul (-(α / 3)) using 1
    rw [sigmaTwo_def]; ring
  have hint : IntervalIntegrable (sigmaTwo α aStar) volume a x := by
    refine Continuous.intervalIntegrable ?_ a x
    exact continuous_const.mul ((continuous_const.sub continuous_id).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Unbounded absorption of $\sigma_{-1}$**: as $x \to (a^*)^-$,
$\int_a^x \sigma_{-1}(t)\,dt \to +\infty$ (hence the damped PML wave vanishes completely at the
outer boundary $a^*$). -/
theorem tendsto_integral_sigmaNegOne_atTop {a aStar : ℝ} (ha : a < aStar) :
    Tendsto (fun x ↦ ∫ t in a..x, sigmaNegOne aStar t) (𝓝[<] aStar) atTop := by
  have hsub_pos : 0 < aStar - a := sub_pos.mpr ha
  have hquot : Tendsto (fun x : ℝ ↦ (aStar - a) / (aStar - x)) (𝓝[<] aStar) atTop := by
    have hden : Tendsto (fun x : ℝ ↦ aStar - x) (𝓝[<] aStar) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : ℝ ↦ aStar - x) aStar :=
          continuousAt_const.sub continuousAt_id
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.mpr hx
    have hinv : Tendsto (fun x : ℝ ↦ (aStar - x)⁻¹) (𝓝[<] aStar) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hmul : Tendsto (fun x : ℝ ↦ (aStar - a) * (aStar - x)⁻¹) (𝓝[<] aStar) atTop :=
      Tendsto.const_mul_atTop hsub_pos hinv
    simpa only [div_eq_mul_inv] using hmul
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((aStar - a) / (aStar - x))) (𝓝[<] aStar) atTop :=
    Real.tendsto_log_atTop.comp hquot
  refine hlog.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with x hx
  exact (integral_sigmaNegOne hx.1.le hx.2).symm

/-- **Unbounded absorption of $\sigma_{-2}$**: as $x \to (a^*)^-$,
$\int_a^x \sigma_{-2}(t)\,dt \to +\infty$. -/
theorem tendsto_integral_sigmaNegTwo_atTop {a aStar : ℝ} (ha : a < aStar) :
    Tendsto (fun x ↦ ∫ t in a..x, sigmaNegTwo aStar t) (𝓝[<] aStar) atTop := by
  have hden : Tendsto (fun x : ℝ ↦ aStar - x) (𝓝[<] aStar) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ ↦ aStar - x) aStar :=
        continuousAt_const.sub continuousAt_id
      simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr hx
  have hdiv : Tendsto (fun x : ℝ ↦ 2 / (aStar - x) - 2 / (aStar - a)) (𝓝[<] aStar) atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ 2 * (aStar - x)⁻¹) (𝓝[<] aStar) atTop :=
      Tendsto.const_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp hden)
    have h2 : Tendsto (fun x : ℝ ↦ 2 * (aStar - x)⁻¹ + -(2 / (aStar - a))) (𝓝[<] aStar) atTop :=
      h1.atTop_add tendsto_const_nhds
    refine h2.congr fun x ↦ ?_
    ring
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with x hx
  exact (integral_sigmaNegTwo hx.1.le hx.2).symm

/-- **Complete boundary absorption for $\sigma_{-1}$**: for $k > 0$, $\omega > 0$, and $a < a^*$,
the damped wave modulus $\|e^{-i k \tilde{x}(x)}\| \to 0$ as $x \to (a^*)^-$. -/
theorem tendsto_norm_pmlWave1D_sigmaNegOne_zero {k ω a aStar : ℝ}
    (hk : 0 < k) (hω : 0 < ω) (ha : a < aStar) :
    Tendsto (fun x ↦ ‖pmlWave1D (-1) k ω a (sigmaNegOne aStar) x‖) (𝓝[<] aStar) (𝓝 0) := by
  have htop := tendsto_integral_sigmaNegOne_atTop ha
  have hscaled : Tendsto (fun x ↦ (k / ω) * ∫ t in a..x, sigmaNegOne aStar t)
      (𝓝[<] aStar) atTop :=
    Tendsto.const_mul_atTop (div_pos hk hω) htop
  have hneg : Tendsto (fun x ↦ -((k / ω) * ∫ t in a..x, sigmaNegOne aStar t))
      (𝓝[<] aStar) atBot :=
    tendsto_neg_atTop_atBot.comp hscaled
  have hexp : Tendsto (fun x ↦ Real.exp (-((k / ω) * ∫ t in a..x, sigmaNegOne aStar t)))
      (𝓝[<] aStar) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  refine hexp.congr fun x ↦ ?_
  rw [norm_pmlWave1D]
  congr 1
  ring

/-- **Finite absorption / residual boundary reflection for $\sigma_2$**: at the outer Dirichlet
boundary $x = a^*$, the total absorption of $\sigma_2$ is finite and equals
$\frac{\alpha}{3} (a^* - a)^3$, leaving strictly positive wave amplitude
$\exp\!\left(-\frac{k \alpha}{3 \omega} (a^* - a)^3\right) > 0$. -/
theorem norm_pmlWave1D_sigmaTwo_pos_at_outer (k ω α a aStar : ℝ) :
    ‖pmlWave1D (-1) k ω a (sigmaTwo α aStar) aStar‖ =
      Real.exp (-(k / ω) * (α / 3 * (aStar - a) ^ 3)) ∧
    0 < ‖pmlWave1D (-1) k ω a (sigmaTwo α aStar) aStar‖ := by
  have heq : ‖pmlWave1D (-1) k ω a (sigmaTwo α aStar) aStar‖ =
      Real.exp (-(k / ω) * (α / 3 * (aStar - a) ^ 3)) := by
    rw [norm_pmlWave1D, integral_sigmaTwo]
    congr 1
    ring
  exact ⟨heq, heq ▸ Real.exp_pos _⟩

end StretchingProfiles

/-! ### 4. 3D Stretched PML Laplacian and Physical-Domain Reduction (Eq. (6)) -/

section PMLLaplacian3D

/-- 1D coordinate slice of a 3D field `u : EuclideanSpace ℝ (Fin 3) → ℂ` along coordinate
axis `i : Fin 3` through point `x`. -/
def coordSlice3D (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (t : ℝ) : ℂ :=
  u (WithLp.toLp 2 (Function.update x.ofLp i t))

/-- Definitional expansion of `HelmholtzPML.coordSlice3D`. -/
theorem coordSlice3D_def (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (t : ℝ) :
    coordSlice3D u x i t = u (WithLp.toLp 2 (Function.update x.ofLp i t)) := rfl

/-- The 3D **stretched PML Laplacian** (Eq. `(6)` of `arXiv:2211.06859`):
$\Delta_{\mathrm{pml}} u = \frac{\partial^2 u}{\partial x_{\mathrm{pml}}^2} +
\frac{\partial^2 u}{\partial y_{\mathrm{pml}}^2} +
\frac{\partial^2 u}{\partial z_{\mathrm{pml}}^2}$
for coordinate-wise stretching profiles `σ : Fin 3 → ℝ → ℝ` and angular frequency `ω`. -/
noncomputable def pmlLaplacian3D (ω : ℝ) (σ : Fin 3 → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  pmlSecondDeriv1D ω (σ 0) (coordSlice3D u x 0) (x 0) +
    pmlSecondDeriv1D ω (σ 1) (coordSlice3D u x 1) (x 1) +
    pmlSecondDeriv1D ω (σ 2) (coordSlice3D u x 2) (x 2)

/-- Definitional expansion of `HelmholtzPML.pmlLaplacian3D`. -/
theorem pmlLaplacian3D_def (ω : ℝ) (σ : Fin 3 → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    pmlLaplacian3D ω σ u x =
      pmlSecondDeriv1D ω (σ 0) (coordSlice3D u x 0) (x 0) +
        pmlSecondDeriv1D ω (σ 1) (coordSlice3D u x 1) (x 1) +
        pmlSecondDeriv1D ω (σ 2) (coordSlice3D u x 2) (x 2) := rfl

/-- The 3D **PML Helmholtz operator** $-(\Delta_{\mathrm{pml}} + k(x)^2) u(x)$ on
$\Omega_{\mathrm{PML}} \subseteq \mathbb{R}^3$. -/
noncomputable def pmlHelmholtzOp3D (ω : ℝ) (σ : Fin 3 → ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -(pmlLaplacian3D ω σ u x + ((k x : ℂ) ^ 2) * u x)

/-- Definitional expansion of `HelmholtzPML.pmlHelmholtzOp3D`. -/
theorem pmlHelmholtzOp3D_def (ω : ℝ) (σ : Fin 3 → ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    pmlHelmholtzOp3D ω σ k u x = -(pmlLaplacian3D ω σ u x + ((k x : ℂ) ^ 2) * u x) := rfl

private lemma coordSlice3D_eq_add_smul (u : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    coordSlice3D u x i t =
      u (x + (t - x i) • (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  rw [coordSlice3D_def]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp [EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply]
  · simp [EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply, hj]

private lemma deriv_coordSlice3D_eq_fderiv (u : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ)
    (hd : DifferentiableAt ℝ u (WithLp.toLp 2 (Function.update x.ofLp i t))) :
    deriv (coordSlice3D u x i) t =
      fderiv ℝ u (WithLp.toLp 2 (Function.update x.ofLp i t))
        (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hpath : HasDerivAt (fun s : ℝ ↦ x + (s - x i) • e) e t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - x i) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (x i)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - x i) • e) ((1 : ℝ) • e) t := h1.smul_const e
    simpa [one_smul] using h2.const_add x
  have hpt : x + (t - x i) • e = WithLp.toLp 2 (Function.update x.ofLp i t) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [e, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply]
    · simp [e, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply, hj]
  have hd' : HasFDerivAt u (fderiv ℝ u (x + (t - x i) • e)) (x + (t - x i) • e) := by
    rw [hpt]; exact hd.hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ u (x + (s - x i) • e))
      (fderiv ℝ u (x + (t - x i) • e) e) t :=
    hd'.comp_hasDerivAt t hpath
  have hfun : coordSlice3D u x i = fun s ↦ u (x + (s - x i) • e) := by
    funext s; exact coordSlice3D_eq_add_smul u x i s
  rw [hfun, hcomp.deriv, hpt]

/-- **Physical-domain exactness of the 3D PML Laplacian**: for any $C^2$ field $u$ at $x \in
\mathbb{R}^3$, if all three stretching profiles vanish in a neighborhood of the coordinates of $x$
(as holds inside the physical domain $\Omega$), then $\Delta_{\mathrm{pml}} u(x) = \Delta u(x)$.
-/
theorem pmlLaplacian3D_eq_laplacian_of_zero (ω : ℝ) {σ : Fin 3 → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffAt ℝ 2 u x)
    (hσ : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (x i), σ i t = 0) :
    pmlLaplacian3D ω σ u x = laplacian u x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [pmlLaplacian3D_def, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf_diff,
    Fin.sum_univ_three]
  have hcoord : ∀ i : Fin 3,
      pmlSecondDeriv1D ω (σ i) (coordSlice3D u x i) (x i) =
        fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) := by
    intro i
    rw [pmlSecondDeriv1D_eq_deriv_deriv_of_zero ω _ (hσ i)]
    let e : EuclideanSpace ℝ (Fin 3) := b i
    have hpt_eq : ∀ s : ℝ,
        x + (s - x i) • e = WithLp.toLp 2 (Function.update x.ofLp i s) := by
      intro s
      ext j
      by_cases hj : j = i
      · subst hj
        simp [e, b, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply]
      · simp [e, b, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply, hj]
    have hcont_path : ContinuousAt (fun s : ℝ ↦ x + (s - x i) • e) (x i) :=
      (continuous_const.add
        ((continuous_id.sub continuous_const).smul continuous_const)).continuousAt
    have hpath_at : x + (x i - x i) • e = x := by simp
    have hdiff_u_nhd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
      have h1 : ContDiffAt ℝ 1 u x := hu.of_le (by simp)
      filter_upwards [h1.eventually (by simp)] with y hy
      exact hy.differentiableAt (by simp)
    have hdiff_s_nhd : ∀ᶠ s in 𝓝 (x i),
        DifferentiableAt ℝ u (WithLp.toLp 2 (Function.update x.ofLp i s)) := by
      have htend : Tendsto (fun s : ℝ ↦ x + (s - x i) • e) (𝓝 (x i)) (𝓝 x) := by
        simpa [hpath_at] using hcont_path.tendsto
      filter_upwards [htend.eventually hdiff_u_nhd] with s hs
      rwa [← hpt_eq s]
    have hderiv_eq : deriv (coordSlice3D u x i) =ᶠ[𝓝 (x i)]
        fun s ↦ fderiv ℝ u (x + (s - x i) • e) e := by
      filter_upwards [hdiff_s_nhd] with s hs
      rw [deriv_coordSlice3D_eq_fderiv u x i s hs, ← hpt_eq s]
    have hdiff_df : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y e) x := by
      have hdf_cd : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
      have heval : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ u y e) x :=
        (ContinuousLinearMap.apply ℝ ℂ e).contDiff.contDiffAt.comp x hdf_cd
      exact heval.differentiableAt (by simp)
    have hpath : HasDerivAt (fun s : ℝ ↦ x + (s - x i) • e) e (x i) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - x i) 1 (x i) := by
        simpa using (hasDerivAt_id (x i)).sub_const (x i)
      simpa [one_smul] using (h1.smul_const e).const_add x
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ u (x + (s - x i) • e) e)
        (fderiv ℝ (fun y ↦ fderiv ℝ u y e) x e) (x i) := by
      have hfd : HasFDerivAt (fun y ↦ fderiv ℝ u y e)
          (fderiv ℝ (fun y ↦ fderiv ℝ u y e) x) (x + (x i - x i) • e) := by
        rw [hpath_at]; exact hdiff_df.hasFDerivAt
      exact hfd.comp_hasDerivAt (x i) hpath
    rw [hderiv_eq.deriv_eq, hcomp.deriv]
  rw [hcoord 0, hcoord 1, hcoord 2]

end PMLLaplacian3D

end Papers.arxiv_2211_06859.HelmholtzPML
