module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa D'Amore, Emil Constantinescu, Luisa
   Carracciuolo, "A scalable space-time domain decomposition approach for solving large-scale
   nonlinear regularized inverse ill-posed problems in 4D variational data assimilation",
   arXiv:2205.06649 (v1), https://arxiv.org/abs/2205.06649, DOI:
   https://doi.org/10.1007/s10915-022-01826-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical SWEs, Turkel--Zwas Semi-Discretization, and Scalability (`arXiv:2205.06649`, Sec. 7)

Formalization of Section 7 (*Scalability results*) of L. D'Amore, E. Constantinescu, and
L. Carracciuolo, *A scalable space-time domain decomposition approach for solving large-scale
nonlinear regularized inverse ill-posed problems in 4D variational data assimilation*
(`DD4DVARrevisedversion2021.tex`, lines 1298--1560).

## Main declarations

- **Continuous spherical SWEs (Eqs. (60)–(63), `DD4DVARrevisedversion2021.tex:1318-1368`)**:
  `SphericalParams`, `coriolisParam`, `coriolisMetricU`, `coriolisMetricV`,
  `coriolisMetricVPrinted`, `coriolisMetric_energy_orthogonal`,
  `erratum_equV_printed_energy_ne_zero`, `sweTendencyU`, `sweTendencyV`, `sweTendencyH`,
  `sweTendencyHPrinted`, `sweOperator`, `sweTendencyH_hasDerivAt_expand`,
  `sweOperator_hasDerivAt_eq`, `erratum_equH_printed_zonal_flow_counterexample` (all in
  `Papers.arxiv_2205_06649.ShallowWater`).
- **Turkel--Zwas semi-discretization (Eq. (70) & unnumbered display, `L1372-1418`)**:
  `TurkelZwasGrid`, `TurkelZwasGrid.toSphericalParams`, `turkelZwasU`, `turkelZwasV`,
  `turkelZwasH`, `turkelZwasRHS`, `turkelZwasVPrinted`, `turkelZwasHPrinted`,
  `turkelZwasU_alpha_zero`, `turkelZwasV_alpha_zero`, `turkelZwasH_alpha_zero`,
  `turkelZwasRHS_alpha_zero`, `erratum_turkelZwasV_printed_misses_meridional_advection`,
  `erratum_turkelZwasH_printed_alpha_zero_vanishes`,
  `erratum_turkelZwasH_printed_misses_sigma_and_h`.
- **2D spatial domain sizing (Eqs. (73)–(74), `L1448-1459`)**: `globalSweGridSize`,
  `nlocExtent`, `localSweGridSize`, `localSweGridSize_sub_div`, `localSweGridSize_eq_div_iff`,
  `localSweGridSize_eq_div_of_mul_iff`, `localSweGridSize_gt_div_of_overlap`,
  `localSweGridSize_ge_div`, `erratum_eqR_fails_with_overlap`.
- **Tables 1–3 (`L1465-1553`) and physical witnesses**: `SubdomainBenchmarkEntry`,
  `WeakScalingEntry`, `nlocBenchmarkSeq`, `tabSpaceAndFig5Entries`, `qpBenchmarkSeq`,
  `weakScalingEntries`, `globalSweGridSize_32`, `localSweGridSize_32_no_overlap`,
  `nlocBenchmarkSeq_grid_sizes`, `tabSpaceAndFig5Entries_consistent`,
  `weakScalingEntries_consistent`, `benchmark_tables_strictMono`,
  `tabSpaceAndFig5Entries_avg_speedup_gt_18`, `earthSphericalParams`, `earthSpherical_witness`,
  `earthTurkelZwas_witness`, `earthContinuity_witness`.

## Source correspondence

`DD4DVARrevisedversion2021.tex` (Section 7, lines 1298--1560):
- Eq. (60) (`L1319--1321`) and `F_1` (`L1352--1354`): `coriolisParam`, `coriolisMetricU`,
  `sweTendencyU`.
- Eq. (61) (`L1322--1324`) and `F_2` (`L1355--1357`): `coriolisMetricV` (repaired `-`),
  `sweTendencyV`, `coriolisMetric_energy_orthogonal`, `erratum_equV_printed_energy_ne_zero`.
- Eq. (62) (`L1325`) and `F_3` (`L1358`): `sweTendencyH` (repaired `h v \cos \theta`),
  `sweTendencyH_hasDerivAt_expand`, `erratum_equH_printed_zonal_flow_counterexample`.
- Eq. (63) (`L1335--1368`): `SphericalParams`, `sweOperator`, `sweOperator_hasDerivAt_eq`.
- Eq. (70) and the unnumbered Turkel--Zwas display (`L1372--1418`): `TurkelZwasGrid`,
  `turkelZwasU`, `turkelZwasV` (repaired), `turkelZwasH` (repaired), `turkelZwasRHS`,
  `*_alpha_zero`, and discrepancy disproofs. Since the manuscript indexes `(i, j)` over
  `0..nlon-1 × 0..nlat-1` with stencil offsets `i ± 1, i ± p, j ± 1, j ± q` without specifying
  polar boundary conditions, `TurkelZwasGrid` uses periodic `ZMod nlon` and `ZMod nlat` index
  carriers.
- Eqs. (73) and (74) (`L1448--1459`): `globalSweGridSize`, `nlocExtent`, `localSweGridSize`,
  `localSweGridSize_eq_div_iff`, `localSweGridSize_gt_div_of_overlap`.
- Table 1 (`L1465--1478`), Table 2 (`L1463, L1490--1502`), and Table 3 (`L1533--1553`):
  `SubdomainBenchmarkEntry`, `WeakScalingEntry`, `tabSpaceAndFig5Entries`, `weakScalingEntries`,
  `tabSpaceAndFig5Entries_avg_speedup_gt_18`, and exact grid-size consistency theorems.

## Formalization Notes

Five discrepancies in Section 7 are recorded, disproved, and repaired:
1. **Eq. (61) (`L1323, L1356`)**: prints `+ (f + u \tan \theta / a) u`, breaking kinetic energy
   neutrality. Repaired to `- (f + u \tan \theta / a) u` (`coriolisMetricV`), restoring
   `coriolisMetric_energy_orthogonal` (`erratum_equV_printed_energy_ne_zero`).
2. **Eq. (62) (`L1325, L1358`)**: prints `\partial(h u \cos \theta)/\partial\theta` instead of
   `\partial(h v \cos \theta)/\partial\theta` (`sweTendencyH`,
   `erratum_equH_printed_zonal_flow_counterexample`).
3. **Semi-discrete `V_{i,j}` following Eq. (70) (`L1406`)**: prints `u_{i,j+1} - u_{i,j-1}`
   instead of `v_{i,j+1} - v_{i,j-1}` (`turkelZwasV`,
   `erratum_turkelZwasV_printed_misses_meridional_advection`).
4. **Semi-discrete `H_{i,j}` following Eq. (70) (`L1411--1417`)**: prints outer factor `-\alpha`
   (collapsing `H_{i,j}` to `0` at `\alpha = 0`) and omits `h_{i,j} / \cos \theta_j` on the
   meridional divergence term; repaired in `turkelZwasH` using directional finite-difference
   scaling factors `-\sigma_{lon}` and `-\sigma_{lat}` matching `U_{i,j}, V_{i,j}` (which
   collapse to `-\sigma` when `\sigma_{lon} = \sigma_{lat} = \sigma`) together with
   `h_{i,j} / \cos \theta_j` on the meridional divergence term
   (`erratum_turkelZwasH_printed_alpha_zero_vanishes`,
   `erratum_turkelZwasH_printed_misses_sigma_and_h`).
5. **Eqs. (73) and (74) (`L1450--1458`)**: assert `M / p = nloc_x * nloc_y * 3` with
   `nloc_x = n / p_1 + 2 o_x`, `nloc_y = n / p_2 + 2 o_y`; for `n, p_1, p_2 > 0`, equality holds
   iff `o_x = 0 ∧ o_y = 0`, and strict inequality holds when `0 < o_x ∨ 0 < o_y`
   (`localSweGridSize_eq_div_iff`, `localSweGridSize_gt_div_of_overlap`,
   `erratum_eqR_fails_with_overlap`).
-/

public section

namespace Papers.arxiv_2205_06649.ShallowWater

/-! ### 1. Continuous Shallow Water Equations on the Sphere -/

section ContinuousSWE

/-- Physical parameters $(a, g, \Omega)$ for the shallow water equations on a rotating sphere. -/
@[ext]
structure SphericalParams where
  /-- Planetary radius $a$. -/
  radius : ℝ
  /-- Gravitational acceleration $g$. -/
  grav : ℝ
  /-- Planetary angular speed $\Omega$. -/
  omega : ℝ

/-- Coriolis parameter $f(\theta) = 2 \Omega \sin \theta$. -/
noncomputable def coriolisParam (p : SphericalParams) (θ : ℝ) : ℝ :=
  2 * p.omega * Real.sin θ

/-- Definitional unfolding of `coriolisParam`. -/
theorem coriolisParam_def (p : SphericalParams) (θ : ℝ) :
    coriolisParam p θ = 2 * p.omega * Real.sin θ := by rfl

@[simp, grind =]
theorem coriolisParam_apply (p : SphericalParams) (θ : ℝ) :
    coriolisParam p θ = 2 * p.omega * Real.sin θ := by rfl

/-- Combined Coriolis and spherical metric term in the zonal momentum equation
(Eq. (60), `DD4DVARrevisedversion2021.tex:1320`): $(f(\theta) + u \tan \theta / a) v$. -/
noncomputable def coriolisMetricU (p : SphericalParams) (θ u v : ℝ) : ℝ :=
  (coriolisParam p θ + u * Real.tan θ / p.radius) * v

/-- Definitional unfolding of `coriolisMetricU`. -/
theorem coriolisMetricU_def (p : SphericalParams) (θ u v : ℝ) :
    coriolisMetricU p θ u v = (coriolisParam p θ + u * Real.tan θ / p.radius) * v := by rfl

@[simp, grind =]
theorem coriolisMetricU_apply (p : SphericalParams) (θ u v : ℝ) :
    coriolisMetricU p θ u v = (coriolisParam p θ + u * Real.tan θ / p.radius) * v := by rfl

/-- Repaired Coriolis and spherical metric term in the meridional momentum equation
(Eq. (61), `DD4DVARrevisedversion2021.tex:1323`): $-(f(\theta) + u \tan \theta / a) u$. -/
noncomputable def coriolisMetricV (p : SphericalParams) (θ u : ℝ) : ℝ :=
  -(coriolisParam p θ + u * Real.tan θ / p.radius) * u

/-- Definitional unfolding of `coriolisMetricV`. -/
theorem coriolisMetricV_def (p : SphericalParams) (θ u : ℝ) :
    coriolisMetricV p θ u = -(coriolisParam p θ + u * Real.tan θ / p.radius) * u := by rfl

@[simp, grind =]
theorem coriolisMetricV_apply (p : SphericalParams) (θ u : ℝ) :
    coriolisMetricV p θ u = -(coriolisParam p θ + u * Real.tan θ / p.radius) * u := by rfl

/-- Printed positive-sign Coriolis/metric expression in Eq. (61) (`L1323, L1356`). -/
noncomputable def coriolisMetricVPrinted (p : SphericalParams) (θ u : ℝ) : ℝ :=
  (coriolisParam p θ + u * Real.tan θ / p.radius) * u

/-- Definitional unfolding of `coriolisMetricVPrinted`. -/
theorem coriolisMetricVPrinted_def (p : SphericalParams) (θ u : ℝ) :
    coriolisMetricVPrinted p θ u = (coriolisParam p θ + u * Real.tan θ / p.radius) * u := by rfl

/-- Kinetic energy orthogonality of the repaired spherical Coriolis and metric terms:
$u \, \mathrm{coriolisMetricU}(p, \theta, u, v) + v \, \mathrm{coriolisMetricV}(p, \theta, u) = 0$.
-/
theorem coriolisMetric_energy_orthogonal (p : SphericalParams) (θ u v : ℝ) :
    u * coriolisMetricU p θ u v + v * coriolisMetricV p θ u = 0 := by
  rw [coriolisMetricU_def p, coriolisMetricV_def p]
  ring

/-- Counterexample for printed Eq. (61) (`L1323, L1356`): the printed `+` sign breaks kinetic
energy orthogonality whenever the Coriolis/metric factor and both velocities are nonzero. -/
theorem erratum_equV_printed_energy_ne_zero (p : SphericalParams) (θ u v : ℝ)
    (hc : coriolisParam p θ + u * Real.tan θ / p.radius ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    u * coriolisMetricU p θ u v + v * coriolisMetricVPrinted p θ u ≠ 0 := by
  rw [coriolisMetricU_def, coriolisMetricVPrinted_def]
  have hfac : u * ((coriolisParam p θ + u * Real.tan θ / p.radius) * v) +
      v * ((coriolisParam p θ + u * Real.tan θ / p.radius) * u) =
      2 * (coriolisParam p θ + u * Real.tan θ / p.radius) * u * v := by ring
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hu) hv

/-- Continuous zonal velocity tendency $F_1$ (Eq. (60), `L1319--1321`). -/
noncomputable def sweTendencyU (p : SphericalParams) (θ u v uLam uTheta hLam : ℝ) : ℝ :=
  -(1 / (p.radius * Real.cos θ)) * (u * uLam + v * Real.cos θ * uTheta) +
    coriolisMetricU p θ u v - (p.grav / (p.radius * Real.cos θ)) * hLam

/-- Definitional unfolding of `sweTendencyU`. -/
theorem sweTendencyU_def (p : SphericalParams) (θ u v uLam uTheta hLam : ℝ) :
    sweTendencyU p θ u v uLam uTheta hLam =
      -(1 / (p.radius * Real.cos θ)) * (u * uLam + v * Real.cos θ * uTheta) +
        coriolisMetricU p θ u v - (p.grav / (p.radius * Real.cos θ)) * hLam := by rfl

@[simp, grind =]
theorem sweTendencyU_apply (p : SphericalParams) (θ u v uLam uTheta hLam : ℝ) :
    sweTendencyU p θ u v uLam uTheta hLam =
      -(1 / (p.radius * Real.cos θ)) * (u * uLam + v * Real.cos θ * uTheta) +
        coriolisMetricU p θ u v - (p.grav / (p.radius * Real.cos θ)) * hLam := by rfl

/-- Repaired continuous meridional velocity tendency $F_2$ (Eq. (61), `L1322--1324`),
using `-` on the Coriolis/metric term. -/
noncomputable def sweTendencyV (p : SphericalParams) (θ u v vLam vTheta hTheta : ℝ) : ℝ :=
  -(1 / (p.radius * Real.cos θ)) * (u * vLam + v * Real.cos θ * vTheta) +
    coriolisMetricV p θ u - (p.grav / p.radius) * hTheta

/-- Definitional unfolding of `sweTendencyV`. -/
theorem sweTendencyV_def (p : SphericalParams) (θ u v vLam vTheta hTheta : ℝ) :
    sweTendencyV p θ u v vLam vTheta hTheta =
      -(1 / (p.radius * Real.cos θ)) * (u * vLam + v * Real.cos θ * vTheta) +
        coriolisMetricV p θ u - (p.grav / p.radius) * hTheta := by rfl

@[simp, grind =]
theorem sweTendencyV_apply (p : SphericalParams) (θ u v vLam vTheta hTheta : ℝ) :
    sweTendencyV p θ u v vLam vTheta hTheta =
      -(1 / (p.radius * Real.cos θ)) * (u * vLam + v * Real.cos θ * vTheta) +
        coriolisMetricV p θ u - (p.grav / p.radius) * hTheta := by rfl

/-- Repaired continuous fluid height tendency $F_3$ (Eq. (62), `L1325, L1358`),
taking `huLam = ∂(h u)/∂λ` and `hvCosTheta = ∂(h v cos θ)/∂θ`. -/
noncomputable def sweTendencyH (p : SphericalParams) (huLam hvCosTheta θ : ℝ) : ℝ :=
  -(1 / (p.radius * Real.cos θ)) * (huLam + hvCosTheta)

/-- Definitional unfolding of `sweTendencyH`. -/
theorem sweTendencyH_def (p : SphericalParams) (huLam hvCosTheta θ : ℝ) :
    sweTendencyH p huLam hvCosTheta θ =
      -(1 / (p.radius * Real.cos θ)) * (huLam + hvCosTheta) := by rfl

@[simp, grind =]
theorem sweTendencyH_apply (p : SphericalParams) (huLam hvCosTheta θ : ℝ) :
    sweTendencyH p huLam hvCosTheta θ =
      -(1 / (p.radius * Real.cos θ)) * (huLam + hvCosTheta) := by rfl

/-- Printed height tendency (Eq. (62), `L1325, L1358`) taking `∂(h u cos θ)/∂θ`. -/
noncomputable def sweTendencyHPrinted (p : SphericalParams) (huLam huCosTheta θ : ℝ) : ℝ :=
  -(1 / (p.radius * Real.cos θ)) * (huLam + huCosTheta)

/-- Definitional unfolding of `sweTendencyHPrinted`. -/
theorem sweTendencyHPrinted_def (p : SphericalParams) (huLam huCosTheta θ : ℝ) :
    sweTendencyHPrinted p huLam huCosTheta θ =
      -(1 / (p.radius * Real.cos θ)) * (huLam + huCosTheta) := by rfl

/-- Continuous spherical shallow water operator $\mathcal{M}(\mathbf{Z}) = (F_1, F_2, F_3)$
(Eq. (63), `L1335--1368`) on scalar fields $u, v, h : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$.
-/
noncomputable def sweOperator (p : SphericalParams) (u v h : ℝ → ℝ → ℝ) (lam θ : ℝ) :
    ℝ × ℝ × ℝ :=
  (sweTendencyU p θ (u lam θ) (v lam θ)
      (deriv (fun x ↦ u x θ) lam) (deriv (u lam) θ) (deriv (fun x ↦ h x θ) lam),
    sweTendencyV p θ (u lam θ) (v lam θ)
      (deriv (fun x ↦ v x θ) lam) (deriv (v lam) θ) (deriv (h lam) θ),
    sweTendencyH p (deriv (fun x ↦ h x θ * u x θ) lam)
      (deriv (fun y ↦ h lam y * v lam y * Real.cos y) θ) θ)

/-- Definitional unfolding of `sweOperator`. -/
theorem sweOperator_def (p : SphericalParams) (u v h : ℝ → ℝ → ℝ) (lam θ : ℝ) :
    sweOperator p u v h lam θ =
      (sweTendencyU p θ (u lam θ) (v lam θ)
          (deriv (fun x ↦ u x θ) lam) (deriv (u lam) θ) (deriv (fun x ↦ h x θ) lam),
        sweTendencyV p θ (u lam θ) (v lam θ)
          (deriv (fun x ↦ v x θ) lam) (deriv (v lam) θ) (deriv (h lam) θ),
        sweTendencyH p (deriv (fun x ↦ h x θ * u x θ) lam)
          (deriv (fun y ↦ h lam y * v lam y * Real.cos y) θ) θ) := by rfl

@[simp, grind =]
theorem sweOperator_apply (p : SphericalParams) (u v h : ℝ → ℝ → ℝ) (lam θ : ℝ) :
    sweOperator p u v h lam θ =
      (sweTendencyU p θ (u lam θ) (v lam θ)
          (deriv (fun x ↦ u x θ) lam) (deriv (u lam) θ) (deriv (fun x ↦ h x θ) lam),
        sweTendencyV p θ (u lam θ) (v lam θ)
          (deriv (fun x ↦ v x θ) lam) (deriv (v lam) θ) (deriv (h lam) θ),
        sweTendencyH p (deriv (fun x ↦ h x θ * u x θ) lam)
          (deriv (fun y ↦ h lam y * v lam y * Real.cos y) θ) θ) := by rfl

/-- Product-rule advection-divergence expansion of the spherical continuity tendency
`sweTendencyH` under explicit `HasDerivAt` regularity for $h, u, v$ at $(\lambda, \theta)$ and
geometric guards `p.radius ≠ 0` and `Real.cos θ ≠ 0`. -/
theorem sweTendencyH_hasDerivAt_expand (p : SphericalParams) (h u v : ℝ → ℝ → ℝ)
    (lam θ hhLam huLam hhTheta hvTheta : ℝ)
    (hp : p.radius ≠ 0) (hcos : Real.cos θ ≠ 0)
    (hhLamD : HasDerivAt (fun x ↦ h x θ) hhLam lam)
    (huLamD : HasDerivAt (fun x ↦ u x θ) huLam lam)
    (hhThetaD : HasDerivAt (h lam) hhTheta θ)
    (hvThetaD : HasDerivAt (v lam) hvTheta θ) :
    -(1 / (p.radius * Real.cos θ)) *
        (deriv (fun x ↦ h x θ * u x θ) lam +
          deriv (fun y ↦ h lam y * v lam y * Real.cos y) θ) =
      -(1 / (p.radius * Real.cos θ)) *
          (u lam θ * hhLam + v lam θ * Real.cos θ * hhTheta) -
        h lam θ *
          (huLam / (p.radius * Real.cos θ) + hvTheta / p.radius -
            v lam θ * Real.tan θ / p.radius) := by
  have h1 : deriv (fun x ↦ h x θ * u x θ) lam = hhLam * u lam θ + h lam θ * huLam :=
    (hhLamD.mul huLamD).deriv
  have h2 : deriv (fun y ↦ h lam y * v lam y * Real.cos y) θ =
      (hhTheta * v lam θ + h lam θ * hvTheta) * Real.cos θ +
        h lam θ * v lam θ * (-Real.sin θ) :=
    ((hhThetaD.mul hvThetaD).mul (Real.hasDerivAt_cos θ)).deriv
  have hrad : p.radius ≠ 0 := hp
  rw [h1, h2, Real.tan_eq_sin_div_cos]
  field_simp [hrad, hcos]
  ring

/-- Evaluation of `sweOperator` on differentiable fields $(u, v, h)$ in terms of explicit partial
derivatives at $(\lambda, \theta)$. -/
theorem sweOperator_hasDerivAt_eq (p : SphericalParams) (u v h : ℝ → ℝ → ℝ)
    (lam θ uLam uTheta vLam vTheta hLam hTheta : ℝ)
    (hp : p.radius ≠ 0) (hcos : Real.cos θ ≠ 0)
    (huLamD : HasDerivAt (fun x ↦ u x θ) uLam lam)
    (huThetaD : HasDerivAt (u lam) uTheta θ)
    (hvLamD : HasDerivAt (fun x ↦ v x θ) vLam lam)
    (hvThetaD : HasDerivAt (v lam) vTheta θ)
    (hhLamD : HasDerivAt (fun x ↦ h x θ) hLam lam)
    (hhThetaD : HasDerivAt (h lam) hTheta θ) :
    sweOperator p u v h lam θ =
      (sweTendencyU p θ (u lam θ) (v lam θ) uLam uTheta hLam,
        sweTendencyV p θ (u lam θ) (v lam θ) vLam vTheta hTheta,
        -(1 / (p.radius * Real.cos θ)) *
            (u lam θ * hLam + v lam θ * Real.cos θ * hTheta) -
          h lam θ *
            (uLam / (p.radius * Real.cos θ) + vTheta / p.radius -
              v lam θ * Real.tan θ / p.radius)) := by
  rw [sweOperator_def, huLamD.deriv, huThetaD.deriv, hhLamD.deriv,
    hvLamD.deriv, hvThetaD.deriv, hhThetaD.deriv, sweTendencyH_def]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact sweTendencyH_hasDerivAt_expand p h u v lam θ hLam uLam hTheta vTheta hp hcos
    hhLamD huLamD hhThetaD hvThetaD

/-- Counterexample for printed Eq. (62) (`L1325, L1358`): for a steady purely zonal flow
$u(\lambda, \theta) = \sin \theta$, $v \equiv 0$, $h \equiv 1$ at $\theta = 0$, the repaired
continuity tendency vanishes while the printed `h u \cos \theta` formula equals
`-1 / p.radius ≠ 0`. -/
theorem erratum_equH_printed_zonal_flow_counterexample (p : SphericalParams) (hp : p.radius ≠ 0) :
    let u : ℝ → ℝ → ℝ := fun _ θ ↦ Real.sin θ
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    (sweOperator p u v h 0 0).2.2 = 0 ∧
      sweTendencyHPrinted p (deriv (fun x ↦ h x 0 * u x 0) 0)
          (deriv (fun y ↦ h 0 y * u 0 y * Real.cos y) 0) 0 = -(1 / p.radius) ∧
      -(1 / p.radius) ≠ 0 := by
  dsimp only
  have h1 : deriv (fun x : ℝ ↦ (1 : ℝ) * Real.sin 0) 0 = 0 := by simp
  have h2 : deriv (fun y : ℝ ↦ (1 : ℝ) * 0 * Real.cos y) 0 = 0 := by simp
  have hpr : deriv (fun y : ℝ ↦ (1 : ℝ) * Real.sin y * Real.cos y) 0 = 1 := by
    have hd : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) * Real.sin y * Real.cos y)
        ((0 * Real.sin 0 + 1 * Real.cos 0) * Real.cos 0 +
          1 * Real.sin 0 * (-Real.sin 0)) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).mul (Real.hasDerivAt_sin 0)).mul
        (Real.hasDerivAt_cos 0))
    rw [hd.deriv]; simp
  refine ⟨?_, ?_, neg_ne_zero.mpr (one_div_ne_zero hp)⟩
  · rw [sweOperator_def, sweTendencyH_def, h1, h2]; ring
  · rw [sweTendencyHPrinted_def, h1, hpr]; simp

end ContinuousSWE

/-! ### 2. Turkel--Zwas Semi-Discretization on a Periodic Latitude-Longitude Grid -/

section TurkelZwas

/-- Parameters of the unstaggered Turkel--Zwas spatial semi-discretization
(Eq. (70) and following display, `DD4DVARrevisedversion2021.tex:1372-1418`) on an
`nlon × nlat` grid. -/
@[ext]
structure TurkelZwasGrid (nlon nlat : ℕ) where
  /-- Coarse-to-fine longitudinal step ratio $p$. -/
  pStep : ℕ
  /-- Coarse-to-fine latitudinal step ratio $q$. -/
  qStep : ℕ
  /-- Spatial averaging weight $\alpha$. -/
  alpha : ℝ
  /-- Longitudinal mesh scaling $\sigma_{\mathrm{lon}}$. -/
  sigmaLon : ℝ
  /-- Latitudinal mesh scaling $\sigma_{\mathrm{lat}}$. -/
  sigmaLat : ℝ
  /-- Planetary radius $a$. -/
  radius : ℝ
  /-- Gravitational acceleration $g$. -/
  grav : ℝ
  /-- Planetary angular speed $\Omega$. -/
  omega : ℝ
  /-- Grid latitude $\theta_j$ at latitudinal index $j$. -/
  theta : ZMod nlat → ℝ

/-- Underlying `SphericalParams` extracted from a `TurkelZwasGrid`. -/
def TurkelZwasGrid.toSphericalParams {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat) :
    SphericalParams where
  radius := g.radius
  grav := g.grav
  omega := g.omega

/-- Definitional unfolding of `TurkelZwasGrid.toSphericalParams`. -/
theorem TurkelZwasGrid.toSphericalParams_def {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat) :
    g.toSphericalParams = { radius := g.radius, grav := g.grav, omega := g.omega } := by rfl

@[simp, grind =]
theorem TurkelZwasGrid.toSphericalParams_radius {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat) :
    g.toSphericalParams.radius = g.radius := by rfl

@[simp, grind =]
theorem TurkelZwasGrid.toSphericalParams_grav {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat) :
    g.toSphericalParams.grav = g.grav := by rfl

@[simp, grind =]
theorem TurkelZwasGrid.toSphericalParams_omega {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat) :
    g.toSphericalParams.omega = g.omega := by rfl

/-- Turkel--Zwas zonal velocity tendency $U_{i,j}$ (unnumbered semi-discrete display following
Eq. (70), `DD4DVARrevisedversion2021.tex:1399-1404`). -/
noncomputable def turkelZwasU {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) : ℝ :=
  let ip : ZMod nlon := (g.pStep : ZMod nlon);
  -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (u (i + 1) j - u (i - 1) j) -
    g.sigmaLat * v i j * (u i (j + 1) - u i (j - 1)) -
    g.sigmaLon * (g.grav / ((g.pStep : ℝ) * Real.cos (g.theta j))) *
      (h (i + ip) j - h (i - ip) j) +
    2 * ((1 - g.alpha) * coriolisMetricU g.toSphericalParams (g.theta j) (u i j) (v i j) +
      (g.alpha / 2) *
        coriolisMetricU g.toSphericalParams (g.theta j) (u (i + ip) j) (v (i + ip) j) +
      (g.alpha / 2) *
        coriolisMetricU g.toSphericalParams (g.theta j) (u (i - ip) j) (v (i - ip) j))

/-- Definitional unfolding of `turkelZwasU`. -/
theorem turkelZwasU_def {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) :
    turkelZwasU g u v h i j =
      let ip : ZMod nlon := (g.pStep : ZMod nlon);
      -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (u (i + 1) j - u (i - 1) j) -
        g.sigmaLat * v i j * (u i (j + 1) - u i (j - 1)) -
        g.sigmaLon * (g.grav / ((g.pStep : ℝ) * Real.cos (g.theta j))) *
          (h (i + ip) j - h (i - ip) j) +
        2 * ((1 - g.alpha) * coriolisMetricU g.toSphericalParams (g.theta j) (u i j) (v i j) +
          (g.alpha / 2) *
            coriolisMetricU g.toSphericalParams (g.theta j) (u (i + ip) j) (v (i + ip) j) +
          (g.alpha / 2) *
            coriolisMetricU g.toSphericalParams (g.theta j) (u (i - ip) j) (v (i - ip) j)) := by rfl

/-- Repaired Turkel--Zwas meridional velocity tendency $V_{i,j}$ (unnumbered semi-discrete display
following Eq. (70), `L1405-1410`), using `v i (j + 1) - v i (j - 1)` in `L1406`. -/
noncomputable def turkelZwasV {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) : ℝ :=
  let jq : ZMod nlat := (g.qStep : ZMod nlat);
  -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (v (i + 1) j - v (i - 1) j) -
    g.sigmaLat * v i j * (v i (j + 1) - v i (j - 1)) -
    g.sigmaLat * (g.grav / (g.qStep : ℝ)) * (h i (j + jq) - h i (j - jq)) +
    2 * ((1 - g.alpha) * coriolisMetricV g.toSphericalParams (g.theta j) (u i j) +
      (g.alpha / 2) * coriolisMetricV g.toSphericalParams (g.theta (j + jq)) (u i (j + jq)) +
      (g.alpha / 2) * coriolisMetricV g.toSphericalParams (g.theta (j - jq)) (u i (j - jq)))

/-- Definitional unfolding of `turkelZwasV`. -/
theorem turkelZwasV_def {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) :
    turkelZwasV g u v h i j =
      let jq : ZMod nlat := (g.qStep : ZMod nlat);
      -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (v (i + 1) j - v (i - 1) j) -
        g.sigmaLat * v i j * (v i (j + 1) - v i (j - 1)) -
        g.sigmaLat * (g.grav / (g.qStep : ℝ)) * (h i (j + jq) - h i (j - jq)) +
        2 * ((1 - g.alpha) * coriolisMetricV g.toSphericalParams (g.theta j) (u i j) +
          (g.alpha / 2) * coriolisMetricV g.toSphericalParams (g.theta (j + jq)) (u i (j + jq)) +
          (g.alpha / 2) *
            coriolisMetricV g.toSphericalParams (g.theta (j - jq)) (u i (j - jq))) := by rfl

/-- Repaired Turkel--Zwas height tendency $H_{i,j}$ (unnumbered semi-discrete display following
Eq. (70), `L1411-1417`): replaces the printed outer `-\alpha` with the directional grid-scaling
factors `-\sigma_{lon}` (on longitudinal differences) and `-\sigma_{lat}` (on latitudinal
differences), matching $U_{i,j}$ and $V_{i,j}$, and restores the omitted $h_{i,j} / \cos \theta_j$
factor on the meridional divergence term. -/
noncomputable def turkelZwasH {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) : ℝ :=
  let ip : ZMod nlon := (g.pStep : ZMod nlon);
  let jq : ZMod nlat := (g.qStep : ZMod nlat);
  -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) -
    g.sigmaLat * v i j * (h i (j + 1) - h i (j - 1)) -
    g.sigmaLon * (h i j / Real.cos (g.theta j)) *
      ((1 - g.alpha) * (u (i + ip) j - u (i - ip) j) + (g.alpha / 2) *
        (u (i + ip) (j + jq) - u (i - ip) (j + jq) +
          u (i + ip) (j - jq) - u (i - ip) (j - jq))) * (1 / (g.pStep : ℝ)) -
    g.sigmaLat * (h i j / Real.cos (g.theta j)) *
      ((1 - g.alpha) * (v i (j + jq) * Real.cos (g.theta (j + jq)) -
          v i (j - jq) * Real.cos (g.theta (j - jq))) +
        (g.alpha / 2) * (v (i + ip) (j + jq) * Real.cos (g.theta (j + jq)) -
          v (i + ip) (j - jq) * Real.cos (g.theta (j - jq))) +
        (g.alpha / 2) * (v (i - ip) (j + jq) * Real.cos (g.theta (j + jq)) -
          v (i - ip) (j - jq) * Real.cos (g.theta (j - jq)))) * (1 / (g.qStep : ℝ))

/-- Definitional unfolding of `turkelZwasH`. -/
theorem turkelZwasH_def {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) :
    turkelZwasH g u v h i j =
      let ip : ZMod nlon := (g.pStep : ZMod nlon);
      let jq : ZMod nlat := (g.qStep : ZMod nlat);
      -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) -
        g.sigmaLat * v i j * (h i (j + 1) - h i (j - 1)) -
        g.sigmaLon * (h i j / Real.cos (g.theta j)) *
          ((1 - g.alpha) * (u (i + ip) j - u (i - ip) j) + (g.alpha / 2) *
            (u (i + ip) (j + jq) - u (i - ip) (j + jq) +
              u (i + ip) (j - jq) - u (i - ip) (j - jq))) * (1 / (g.pStep : ℝ)) -
        g.sigmaLat * (h i j / Real.cos (g.theta j)) *
          ((1 - g.alpha) * (v i (j + jq) * Real.cos (g.theta (j + jq)) -
              v i (j - jq) * Real.cos (g.theta (j - jq))) +
            (g.alpha / 2) * (v (i + ip) (j + jq) * Real.cos (g.theta (j + jq)) -
              v (i + ip) (j - jq) * Real.cos (g.theta (j - jq))) +
            (g.alpha / 2) * (v (i - ip) (j + jq) * Real.cos (g.theta (j + jq)) -
              v (i - ip) (j - jq) * Real.cos (g.theta (j - jq)))) *
          (1 / (g.qStep : ℝ)) := by rfl

/-- Full semi-discrete Turkel--Zwas operator $\mathcal{M}_{disc}(\mathbf{Z}_{disc}) = (U, V, H)$
(Eq. (70) and following display, `DD4DVARrevisedversion2021.tex:1372-1418`). -/
noncomputable def turkelZwasRHS {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) :
    (ZMod nlon → ZMod nlat → ℝ) × (ZMod nlon → ZMod nlat → ℝ) × (ZMod nlon → ZMod nlat → ℝ) :=
  (turkelZwasU g u v h, turkelZwasV g u v h, turkelZwasH g u v h)

/-- Definitional unfolding of `turkelZwasRHS`. -/
theorem turkelZwasRHS_def {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) :
    turkelZwasRHS g u v h =
      (turkelZwasU g u v h, turkelZwasV g u v h, turkelZwasH g u v h) := by rfl

@[simp, grind =]
theorem turkelZwasRHS_apply {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) :
    turkelZwasRHS g u v h =
      (turkelZwasU g u v h, turkelZwasV g u v h, turkelZwasH g u v h) := by rfl

/-- Printed Turkel--Zwas $V_{i,j}$ (`L1406`), with `u i (j + 1) - u i (j - 1)`. -/
noncomputable def turkelZwasVPrinted {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) : ℝ :=
  let jq : ZMod nlat := (g.qStep : ZMod nlat);
  -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (v (i + 1) j - v (i - 1) j) -
    g.sigmaLat * v i j * (u i (j + 1) - u i (j - 1)) -
    g.sigmaLat * (g.grav / (g.qStep : ℝ)) * (h i (j + jq) - h i (j - jq)) +
    2 * ((1 - g.alpha) * coriolisMetricV g.toSphericalParams (g.theta j) (u i j) +
      (g.alpha / 2) * coriolisMetricV g.toSphericalParams (g.theta (j + jq)) (u i (j + jq)) +
      (g.alpha / 2) * coriolisMetricV g.toSphericalParams (g.theta (j - jq)) (u i (j - jq)))

/-- Definitional unfolding of `turkelZwasVPrinted`. -/
theorem turkelZwasVPrinted_def {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) :
    turkelZwasVPrinted g u v h i j =
      let jq : ZMod nlat := (g.qStep : ZMod nlat);
      -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (v (i + 1) j - v (i - 1) j) -
        g.sigmaLat * v i j * (u i (j + 1) - u i (j - 1)) -
        g.sigmaLat * (g.grav / (g.qStep : ℝ)) * (h i (j + jq) - h i (j - jq)) +
        2 * ((1 - g.alpha) * coriolisMetricV g.toSphericalParams (g.theta j) (u i j) +
          (g.alpha / 2) * coriolisMetricV g.toSphericalParams (g.theta (j + jq)) (u i (j + jq)) +
          (g.alpha / 2) *
            coriolisMetricV g.toSphericalParams (g.theta (j - jq)) (u i (j - jq))) := by rfl

/-- Printed Turkel--Zwas $H_{i,j}$ (`L1411--1417`), with outer factor `-g.alpha` and
omitted $h_{i,j} / \cos \theta_j$ factor on the meridional divergence term. -/
noncomputable def turkelZwasHPrinted {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) : ℝ :=
  let ip : ZMod nlon := (g.pStep : ZMod nlon);
  let jq : ZMod nlat := (g.qStep : ZMod nlat);
  -g.alpha *
    ((u i j / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) +
      v i j * (h i (j + 1) - h i (j - 1)) +
      (h i j / Real.cos (g.theta j)) *
        ((1 - g.alpha) * (u (i + ip) j - u (i - ip) j) + (g.alpha / 2) *
          (u (i + ip) (j + jq) - u (i - ip) (j + jq) +
            u (i + ip) (j - jq) - u (i - ip) (j - jq))) * (1 / (g.pStep : ℝ)) +
      ((1 - g.alpha) * (v i (j + jq) * Real.cos (g.theta (j + jq)) -
          v i (j - jq) * Real.cos (g.theta (j - jq))) +
        (g.alpha / 2) * (v (i + ip) (j + jq) * Real.cos (g.theta (j + jq)) -
          v (i + ip) (j - jq) * Real.cos (g.theta (j - jq))) +
        (g.alpha / 2) * (v (i - ip) (j + jq) * Real.cos (g.theta (j + jq)) -
          v (i - ip) (j - jq) * Real.cos (g.theta (j - jq)))) * (1 / (g.qStep : ℝ)))

/-- Definitional unfolding of `turkelZwasHPrinted`. -/
theorem turkelZwasHPrinted_def {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat) :
    turkelZwasHPrinted g u v h i j =
      let ip : ZMod nlon := (g.pStep : ZMod nlon);
      let jq : ZMod nlat := (g.qStep : ZMod nlat);
      -g.alpha *
        ((u i j / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) +
          v i j * (h i (j + 1) - h i (j - 1)) +
          (h i j / Real.cos (g.theta j)) *
            ((1 - g.alpha) * (u (i + ip) j - u (i - ip) j) + (g.alpha / 2) *
              (u (i + ip) (j + jq) - u (i - ip) (j + jq) +
                u (i + ip) (j - jq) - u (i - ip) (j - jq))) * (1 / (g.pStep : ℝ)) +
          ((1 - g.alpha) * (v i (j + jq) * Real.cos (g.theta (j + jq)) -
              v i (j - jq) * Real.cos (g.theta (j - jq))) +
            (g.alpha / 2) * (v (i + ip) (j + jq) * Real.cos (g.theta (j + jq)) -
              v (i + ip) (j - jq) * Real.cos (g.theta (j - jq))) +
            (g.alpha / 2) * (v (i - ip) (j + jq) * Real.cos (g.theta (j + jq)) -
              v (i - ip) (j - jq) * Real.cos (g.theta (j - jq)))) *
          (1 / (g.qStep : ℝ))) := by rfl

/-- Unaveraged centered limit ($\alpha = 0, p = 1$) of `turkelZwasU`. -/
theorem turkelZwasU_alpha_zero {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat)
    (hα : g.alpha = 0) (hp : g.pStep = 1) :
    turkelZwasU g u v h i j =
      -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (u (i + 1) j - u (i - 1) j) -
        g.sigmaLat * v i j * (u i (j + 1) - u i (j - 1)) -
        g.sigmaLon * (g.grav / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) +
        2 * coriolisMetricU g.toSphericalParams (g.theta j) (u i j) (v i j) := by
  rw [turkelZwasU_def g, hα, hp]
  simp only [Nat.cast_one, one_mul, sub_zero, zero_div, zero_mul, add_zero]

/-- Unaveraged centered limit ($\alpha = 0, q = 1$) of the repaired `turkelZwasV`. -/
theorem turkelZwasV_alpha_zero {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat)
    (hα : g.alpha = 0) (hq : g.qStep = 1) :
    turkelZwasV g u v h i j =
      -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (v (i + 1) j - v (i - 1) j) -
        g.sigmaLat * v i j * (v i (j + 1) - v i (j - 1)) -
        g.sigmaLat * g.grav * (h i (j + 1) - h i (j - 1)) +
        2 * coriolisMetricV g.toSphericalParams (g.theta j) (u i j) := by
  rw [turkelZwasV_def g, hα, hq]
  simp only [Nat.cast_one, div_one, sub_zero, one_mul, zero_div, zero_mul, add_zero]

/-- Unaveraged centered limit ($\alpha = 0, p = 1, q = 1$) of the repaired `turkelZwasH`. -/
theorem turkelZwasH_alpha_zero {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (i : ZMod nlon) (j : ZMod nlat)
    (hα : g.alpha = 0) (hp : g.pStep = 1) (hq : g.qStep = 1) :
    turkelZwasH g u v h i j =
      -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) -
        g.sigmaLat * v i j * (h i (j + 1) - h i (j - 1)) -
        g.sigmaLon * (h i j / Real.cos (g.theta j)) * (u (i + 1) j - u (i - 1) j) -
        g.sigmaLat * (h i j / Real.cos (g.theta j)) *
          (v i (j + 1) * Real.cos (g.theta (j + 1)) -
            v i (j - 1) * Real.cos (g.theta (j - 1))) := by
  rw [turkelZwasH_def g, hα, hp, hq]
  simp only [Nat.cast_one, sub_zero, one_mul, zero_div, zero_mul, add_zero, div_one, mul_one]

/-- Full unaveraged centered limit ($\alpha = 0, p = 1, q = 1$) of `turkelZwasRHS`. -/
theorem turkelZwasRHS_alpha_zero {nlon nlat : ℕ} (g : TurkelZwasGrid nlon nlat)
    (u v h : ZMod nlon → ZMod nlat → ℝ) (hα : g.alpha = 0) (hp : g.pStep = 1) (hq : g.qStep = 1) :
    turkelZwasRHS g u v h =
      (fun i j ↦
          -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (u (i + 1) j - u (i - 1) j) -
            g.sigmaLat * v i j * (u i (j + 1) - u i (j - 1)) -
            g.sigmaLon * (g.grav / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) +
            2 * coriolisMetricU g.toSphericalParams (g.theta j) (u i j) (v i j),
        fun i j ↦
          -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (v (i + 1) j - v (i - 1) j) -
            g.sigmaLat * v i j * (v i (j + 1) - v i (j - 1)) -
            g.sigmaLat * g.grav * (h i (j + 1) - h i (j - 1)) +
            2 * coriolisMetricV g.toSphericalParams (g.theta j) (u i j),
        fun i j ↦
          -g.sigmaLon * (u i j / Real.cos (g.theta j)) * (h (i + 1) j - h (i - 1) j) -
            g.sigmaLat * v i j * (h i (j + 1) - h i (j - 1)) -
            g.sigmaLon * (h i j / Real.cos (g.theta j)) * (u (i + 1) j - u (i - 1) j) -
            g.sigmaLat * (h i j / Real.cos (g.theta j)) *
              (v i (j + 1) * Real.cos (g.theta (j + 1)) -
                v i (j - 1) * Real.cos (g.theta (j - 1)))) := by
  rw [turkelZwasRHS_def]
  refine Prod.ext (funext fun i ↦ funext fun j ↦ turkelZwasU_alpha_zero g u v h i j hα hp)
    (Prod.ext (funext fun i ↦ funext fun j ↦ turkelZwasV_alpha_zero g u v h i j hα hq)
      (funext fun i ↦ funext fun j ↦ turkelZwasH_alpha_zero g u v h i j hα hp hq))

/-- Counterexample for `L1406` (`V_{i,j}`): for a purely meridional flow ($u \equiv 0$,
$h \equiv 0$) with nonzero $v_{i,j}$ and $v_{i,j+1} - v_{i,j-1}$, `turkelZwasVPrinted` vanishes
while `turkelZwasV` is nonzero whenever `g.sigmaLat ≠ 0`. -/
theorem erratum_turkelZwasV_printed_misses_meridional_advection {nlon nlat : ℕ}
    (g : TurkelZwasGrid nlon nlat) (v : ZMod nlon → ZMod nlat → ℝ)
    (i : ZMod nlon) (j : ZMod nlat)
    (hsig : g.sigmaLat ≠ 0) (hv : v i j ≠ 0) (hdiff : v i (j + 1) - v i (j - 1) ≠ 0) :
    turkelZwasVPrinted g 0 v 0 i j = 0 ∧ turkelZwasV g 0 v 0 i j ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [turkelZwasVPrinted_def]; simp
  · rw [turkelZwasV_def]
    simp only [Pi.zero_apply, zero_div, mul_zero, zero_mul, sub_self, sub_zero,
      coriolisMetricV_def, add_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hsig hv) hdiff

/-- Counterexample for `L1411` (`H_{i,j}`): whenever `g.alpha = 0`, the printed outer factor
`-g.alpha` forces `turkelZwasHPrinted` to vanish identically for every field `(u, v, h)`. -/
theorem erratum_turkelZwasH_printed_alpha_zero_vanishes {nlon nlat : ℕ}
    (g : TurkelZwasGrid nlon nlat) (u v h : ZMod nlon → ZMod nlat → ℝ)
    (i : ZMod nlon) (j : ZMod nlat) (hα : g.alpha = 0) :
    turkelZwasHPrinted g u v h i j = 0 := by
  rw [turkelZwasHPrinted_def g, hα, neg_zero, zero_mul]

/-- Counterexample for `L1411--1417` (`H_{i,j}`) at nonzero $\alpha$: for zero fluid depth
$h \equiv 0$ and purely meridional flow ($u \equiv 0$) with $v$ nonzero, `turkelZwasH` vanishes
whereas `turkelZwasHPrinted` produces a nonzero spurious tendency when `g.alpha ≠ 0` and
`g.qStep ≠ 0`. -/
theorem erratum_turkelZwasH_printed_misses_sigma_and_h {nlon nlat : ℕ}
    (g : TurkelZwasGrid nlon nlat) (v : ZMod nlon → ZMod nlat → ℝ)
    (i : ZMod nlon) (j : ZMod nlat)
    (hα : g.alpha ≠ 0) (hq : g.qStep ≠ 0)
    (hdiv :
      (1 - g.alpha) * (v i (j + (g.qStep : ZMod nlat)) *
          Real.cos (g.theta (j + (g.qStep : ZMod nlat))) -
          v i (j - (g.qStep : ZMod nlat)) *
            Real.cos (g.theta (j - (g.qStep : ZMod nlat)))) +
        (g.alpha / 2) * (v (i + (g.pStep : ZMod nlon)) (j + (g.qStep : ZMod nlat)) *
            Real.cos (g.theta (j + (g.qStep : ZMod nlat))) -
          v (i + (g.pStep : ZMod nlon)) (j - (g.qStep : ZMod nlat)) *
            Real.cos (g.theta (j - (g.qStep : ZMod nlat)))) +
        (g.alpha / 2) * (v (i - (g.pStep : ZMod nlon)) (j + (g.qStep : ZMod nlat)) *
            Real.cos (g.theta (j + (g.qStep : ZMod nlat))) -
          v (i - (g.pStep : ZMod nlon)) (j - (g.qStep : ZMod nlat)) *
            Real.cos (g.theta (j - (g.qStep : ZMod nlat)))) ≠ 0) :
    turkelZwasH g 0 v 0 i j = 0 ∧ turkelZwasHPrinted g 0 v 0 i j ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [turkelZwasH_def]; simp
  · rw [turkelZwasHPrinted_def]
    simp only [Pi.zero_apply, zero_div, mul_zero, zero_mul, sub_self, add_zero, zero_add]
    exact mul_ne_zero (neg_ne_zero.mpr hα)
      (mul_ne_zero hdiv (one_div_ne_zero (Nat.cast_ne_zero.mpr hq)))

end TurkelZwas

/-! ### 3. 2D Spatial Domain Sizing and Overlap Overhead -/

section SpatialSizing

/-- Global shallow-water spatial problem size $M = 3 n^2$ (`nlon = nlat = n`, $n_z = 3$, L1448). -/
noncomputable def globalSweGridSize (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * 3

/-- Definitional unfolding of `globalSweGridSize`. -/
theorem globalSweGridSize_def (n : ℕ) :
    globalSweGridSize n = (n : ℝ) ^ 2 * 3 := by rfl

@[simp, grind =]
theorem globalSweGridSize_apply (n : ℕ) :
    globalSweGridSize n = (n : ℝ) ^ 2 * 3 := by rfl

/-- Local 1D subdomain extent $nloc = n / p + 2 o$ with overlap $o$ (Eq. (74), `L1457`). -/
noncomputable def nlocExtent (n p o : ℕ) : ℝ :=
  (n : ℝ) / (p : ℝ) + 2 * (o : ℝ)

/-- Definitional unfolding of `nlocExtent`. -/
theorem nlocExtent_def (n p o : ℕ) :
    nlocExtent n p o = (n : ℝ) / (p : ℝ) + 2 * (o : ℝ) := by rfl

@[simp, grind =]
theorem nlocExtent_apply (n p o : ℕ) :
    nlocExtent n p o = (n : ℝ) / (p : ℝ) + 2 * (o : ℝ) := by rfl

/-- Local 2D subdomain SWE grid size $nloc_x \times nloc_y \times 3$ (Eq. (73), `L1451`). -/
noncomputable def localSweGridSize (n p1 p2 ox oy : ℕ) : ℝ :=
  nlocExtent n p1 ox * nlocExtent n p2 oy * 3

/-- Definitional unfolding of `localSweGridSize`. -/
theorem localSweGridSize_def (n p1 p2 ox oy : ℕ) :
    localSweGridSize n p1 p2 ox oy = nlocExtent n p1 ox * nlocExtent n p2 oy * 3 := by rfl

@[simp, grind =]
theorem localSweGridSize_apply (n p1 p2 ox oy : ℕ) :
    localSweGridSize n p1 p2 ox oy = nlocExtent n p1 ox * nlocExtent n p2 oy * 3 := by rfl

/-- Exact halo overhead decomposing
`localSweGridSize n p1 p2 ox oy - globalSweGridSize n / (p1 * p2)` for `0 < p1` and `0 < p2`. -/
theorem localSweGridSize_sub_div (n p1 p2 ox oy : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    localSweGridSize n p1 p2 ox oy - globalSweGridSize n / ((p1 : ℝ) * (p2 : ℝ)) =
      6 * ((n : ℝ) / (p1 : ℝ)) * (oy : ℝ) + 6 * (ox : ℝ) * ((n : ℝ) / (p2 : ℝ)) +
        12 * (ox : ℝ) * (oy : ℝ) := by
  have h1 : (p1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1.ne'
  have h2 : (p2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp2.ne'
  simp only [localSweGridSize_def, nlocExtent_def, globalSweGridSize_def]
  field_simp [h1, h2]
  ring

/-- Nonnegativity of halo overhead: `globalSweGridSize n / (p1 * p2) ≤ localSweGridSize`. -/
theorem localSweGridSize_ge_div (n p1 p2 ox oy : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    globalSweGridSize n / ((p1 : ℝ) * (p2 : ℝ)) ≤ localSweGridSize n p1 p2 ox oy := by
  have hdiff := localSweGridSize_sub_div n p1 p2 ox oy hp1 hp2
  have hnonneg :
      0 ≤ 6 * ((n : ℝ) / (p1 : ℝ)) * (oy : ℝ) + 6 * (ox : ℝ) * ((n : ℝ) / (p2 : ℝ)) +
        12 * (ox : ℝ) * (oy : ℝ) := by positivity
  linarith

/-- Sharp characterization of Eqs. (73) and (74) (`L1450--1458`): for positive `n, p1, p2`, the
local subdomain grid size equals `globalSweGridSize n / (p1 * p2)` if and only if both overlap
widths vanish (`ox = 0 ∧ oy = 0`). -/
theorem localSweGridSize_eq_div_iff (n p1 p2 ox oy : ℕ)
    (hn : 0 < n) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    localSweGridSize n p1 p2 ox oy = globalSweGridSize n / ((p1 : ℝ) * (p2 : ℝ)) ↔
      ox = 0 ∧ oy = 0 := by
  have hdiff := localSweGridSize_sub_div n p1 p2 ox oy hp1 hp2
  have hx : 0 < (n : ℝ) / (p1 : ℝ) := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hp1)
  have hy : 0 < (n : ℝ) / (p2 : ℝ) := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hp2)
  constructor
  · intro heq
    have hsum :
        6 * ((n : ℝ) / (p1 : ℝ)) * (oy : ℝ) + 6 * (ox : ℝ) * ((n : ℝ) / (p2 : ℝ)) +
          12 * (ox : ℝ) * (oy : ℝ) = 0 := by linarith
    have ht1 : 0 ≤ 6 * ((n : ℝ) / (p1 : ℝ)) * (oy : ℝ) := by positivity
    have ht2 : 0 ≤ 6 * (ox : ℝ) * ((n : ℝ) / (p2 : ℝ)) := by positivity
    have ht3 : 0 ≤ 12 * (ox : ℝ) * (oy : ℝ) := by positivity
    have hox0 : 6 * (ox : ℝ) * ((n : ℝ) / (p2 : ℝ)) = 0 := by linarith
    have hoy0 : 6 * ((n : ℝ) / (p1 : ℝ)) * (oy : ℝ) = 0 := by linarith
    have hoxR : (ox : ℝ) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hox0).resolve_right hy.ne')).resolve_left (by norm_num)
    have hoyR : (oy : ℝ) = 0 :=
      (mul_eq_zero.mp hoy0).resolve_left (mul_ne_zero (by norm_num) hx.ne')
    exact ⟨Nat.cast_eq_zero.mp hoxR, Nat.cast_eq_zero.mp hoyR⟩
  · rintro ⟨rfl, rfl⟩
    have hzero :
        localSweGridSize n p1 p2 0 0 - globalSweGridSize n / ((p1 : ℝ) * (p2 : ℝ)) = 0 := by
      rw [hdiff]; norm_num
    linarith

/-- Formulation of `localSweGridSize_eq_div_iff` with total subdomain count `p = p1 * p2`. -/
theorem localSweGridSize_eq_div_of_mul_iff (n p p1 p2 ox oy : ℕ)
    (hn : 0 < n) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp : p = p1 * p2) :
    localSweGridSize n p1 p2 ox oy = globalSweGridSize n / (p : ℝ) ↔ ox = 0 ∧ oy = 0 := by
  subst hp
  push_cast
  exact localSweGridSize_eq_div_iff n p1 p2 ox oy hn hp1 hp2

/-- Strict inequality for overlapping subdomains: whenever `0 < ox ∨ 0 < oy` (and
`0 < n, p1, p2`), `localSweGridSize` strictly exceeds `globalSweGridSize n / (p1 * p2)`. -/
theorem localSweGridSize_gt_div_of_overlap (n p1 p2 ox oy : ℕ)
    (hn : 0 < n) (hp1 : 0 < p1) (hp2 : 0 < p2) (ho : 0 < ox ∨ 0 < oy) :
    globalSweGridSize n / ((p1 : ℝ) * (p2 : ℝ)) < localSweGridSize n p1 p2 ox oy := by
  have hle := localSweGridSize_ge_div n p1 p2 ox oy hp1 hp2
  have hne : localSweGridSize n p1 p2 ox oy ≠ globalSweGridSize n / ((p1 : ℝ) * (p2 : ℝ)) := by
    intro heq
    have h0 := (localSweGridSize_eq_div_iff n p1 p2 ox oy hn hp1 hp2).mp heq
    omega
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- Concrete counterexample to Eq. (73) (`L1451`) with unit overlap (`ox = 1, oy = 1`):
for `n = 64`, `p1 = p2 = 2`, `globalSweGridSize 64 / 4 = 3072` whereas `localSweGridSize = 3468`. -/
theorem erratum_eqR_fails_with_overlap :
    globalSweGridSize 64 / ((2 : ℝ) * 2) = 3072 ∧
      localSweGridSize 64 2 2 1 1 = 3468 ∧
      globalSweGridSize 64 / ((2 : ℝ) * 2) < localSweGridSize 64 2 2 1 1 := by
  simp only [globalSweGridSize_def, localSweGridSize_def, nlocExtent_def]
  norm_num

end SpatialSizing

/-! ### 4. Experimental Benchmark Tables and Non-Degenerate Spherical Witnesses -/

section BenchmarksAndWitnesses

/-- Entry of Table 1 (`L1465--1478`) and Table 2 (`L1490--1502`). -/
@[ext]
structure SubdomainBenchmarkEntry where
  /-- Subdomain side grid count $n_{loc}$. -/
  nloc : ℕ
  /-- Subdomain memory footprint on $PE_2$ in Mbyte (Table 1, `L1473`). -/
  memMbyte : ℕ
  /-- Measured GPU/CPU speedup $T_{blas} / T_{cublas}$ (Table 2, `L1495`). -/
  speedup : ℝ
  /-- Exact local 2D SWE grid size $3 n_{loc}^2$. -/
  exactGridSize : ℕ

/-- Entry of Table 3 (`L1533--1553`) for weak scalability at $n_{loc} = 32$. -/
@[ext]
structure WeakScalingEntry where
  /-- Number of space-time subdomains $QP$. -/
  qp : ℕ
  /-- Exact SWE problem size $3 \cdot 32^2 \cdot QP$. -/
  exactGridSize : ℕ
  /-- Two-significant-figure problem size printed in Table 3 (`L1544`). -/
  reportedProblemSize : ℝ
  /-- Measured software scale-up $Sc^{meas}_{1,QP}$ reported in Table 3 (`L1549`). -/
  measuredScaleup : ℝ

/-- Benchmark sequence of subdomain sizes $n_{loc}$ in Tables 1 and 2 (`L1469, L1494`). -/
def nlocBenchmarkSeq : List ℕ := [32, 40, 48, 56, 64, 72, 80, 88]

/-- Definitional unfolding of `nlocBenchmarkSeq`. -/
theorem nlocBenchmarkSeq_def : nlocBenchmarkSeq = [32, 40, 48, 56, 64, 72, 80, 88] := by rfl

/-- Benchmark rows combining Table 1 (`L1469--1473`) and Table 2 (`L1494--1495`). -/
noncomputable def tabSpaceAndFig5Entries : List SubdomainBenchmarkEntry :=
  [ ⟨32, 177, 15.3, 3072⟩, ⟨40, 286, 17.5, 4800⟩,
    ⟨48, 485, 18.08, 6912⟩, ⟨56, 812, 19.0, 9408⟩,
    ⟨64, 1313, 19.8, 12288⟩, ⟨72, 2041, 20.2, 15552⟩,
    ⟨80, 3057, 22.5, 19200⟩, ⟨88, 4427, 20.54, 23232⟩ ]

/-- Definitional unfolding of `tabSpaceAndFig5Entries`. -/
theorem tabSpaceAndFig5Entries_def :
    tabSpaceAndFig5Entries =
      [ ⟨32, 177, 15.3, 3072⟩, ⟨40, 286, 17.5, 4800⟩,
        ⟨48, 485, 18.08, 6912⟩, ⟨56, 812, 19.0, 9408⟩,
        ⟨64, 1313, 19.8, 12288⟩, ⟨72, 2041, 20.2, 15552⟩,
        ⟨80, 3057, 22.5, 19200⟩, ⟨88, 4427, 20.54, 23232⟩ ] := by rfl

/-- Benchmark sequence of subdomain counts $QP$ in Table 3 (`L1537`). -/
def qpBenchmarkSeq : List ℕ := [2, 4, 8, 16, 32, 64]

/-- Definitional unfolding of `qpBenchmarkSeq`. -/
theorem qpBenchmarkSeq_def : qpBenchmarkSeq = [2, 4, 8, 16, 32, 64] := by rfl

/-- Benchmark rows for weak scalability at $n_{loc} = 32$ from Table 3 (`L1537--1549`). -/
noncomputable def weakScalingEntries : List WeakScalingEntry :=
  [ ⟨2, 6144, 6100, 3.3⟩, ⟨4, 12288, 12000, 15.4⟩,
    ⟨8, 24576, 24000, 54.1⟩, ⟨16, 49152, 49000, 123⟩,
    ⟨32, 98304, 98000, 230⟩, ⟨64, 196608, 190000, 320⟩ ]

/-- Definitional unfolding of `weakScalingEntries`. -/
theorem weakScalingEntries_def :
    weakScalingEntries =
      [ ⟨2, 6144, 6100, 3.3⟩, ⟨4, 12288, 12000, 15.4⟩,
        ⟨8, 24576, 24000, 54.1⟩, ⟨16, 49152, 49000, 123⟩,
        ⟨32, 98304, 98000, 230⟩, ⟨64, 196608, 190000, 320⟩ ] := by rfl

/-- Baseline subdomain size $3 \cdot 32^2 = 3072$ for Table 3 (`L1552`). -/
theorem globalSweGridSize_32 : globalSweGridSize 32 = 3072 := by
  rw [globalSweGridSize_def]; norm_num

/-- Non-overlapping local grid size `localSweGridSize 32 1 1 0 0 = 3072`. -/
theorem localSweGridSize_32_no_overlap : localSweGridSize 32 1 1 0 0 = 3072 := by
  simp only [localSweGridSize_def, nlocExtent_def]; norm_num

/-- Exact SWE grid sizes for `nloc ∈ {32, 40, 48, 56, 64, 72, 80, 88}`. -/
theorem nlocBenchmarkSeq_grid_sizes :
    nlocBenchmarkSeq.map (fun n ↦ n ^ 2 * 3) =
      [3072, 4800, 6912, 9408, 12288, 15552, 19200, 23232] := by
  rw [nlocBenchmarkSeq_def]; norm_num

/-- Every entry in `tabSpaceAndFig5Entries` matches `nlocBenchmarkSeq`, has exact grid size
`globalSweGridSize e.nloc`, fits within 5 GB ($< 5000$ Mbyte), and satisfies `15 < speedup < 23`. -/
theorem tabSpaceAndFig5Entries_consistent :
    tabSpaceAndFig5Entries.map SubdomainBenchmarkEntry.nloc = nlocBenchmarkSeq ∧
      tabSpaceAndFig5Entries.map SubdomainBenchmarkEntry.exactGridSize =
        nlocBenchmarkSeq.map (fun n ↦ n ^ 2 * 3) ∧
      ∀ e ∈ tabSpaceAndFig5Entries,
        (e.exactGridSize : ℝ) = globalSweGridSize e.nloc ∧
          e.memMbyte < 5000 ∧ 15 < e.speedup ∧ e.speedup < 23 := by
  rw [tabSpaceAndFig5Entries_def, nlocBenchmarkSeq_def]
  refine ⟨rfl, rfl, fun e he ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [globalSweGridSize_def]; norm_num

/-- Weak-scaling exact grid sizes for `QP ∈ {2, 4, 8, 16, 32, 64}` at $n_{loc} = 32$:
`3 * 32^2 * QP = 3072 * QP`. -/
theorem weakScalingEntries_consistent :
    weakScalingEntries.map WeakScalingEntry.qp = qpBenchmarkSeq ∧
      weakScalingEntries.map WeakScalingEntry.exactGridSize =
        [6144, 12288, 24576, 49152, 98304, 196608] ∧
      ∀ e ∈ weakScalingEntries,
        e.exactGridSize = 3 * 32 ^ 2 * e.qp ∧
          (e.exactGridSize : ℝ) = globalSweGridSize 32 * (e.qp : ℝ) ∧
          e.reportedProblemSize ≤ (e.exactGridSize : ℝ) := by
  rw [weakScalingEntries_def, qpBenchmarkSeq_def]
  refine ⟨rfl, rfl, fun e he ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [globalSweGridSize_def]; norm_num

/-- Strict monotonicity of subdomain memory footprint in Table 1 (`L1473`) and measured weak
scale-up in Table 3 (`L1549`). -/
theorem benchmark_tables_strictMono :
    (tabSpaceAndFig5Entries.map SubdomainBenchmarkEntry.memMbyte).IsChain (· < ·) ∧
      (weakScalingEntries.map WeakScalingEntry.measuredScaleup).IsChain (· < ·) := by
  rw [tabSpaceAndFig5Entries_def, weakScalingEntries_def]
  norm_num [List.isChain_cons_cons]

/-- Average GPU/CPU speedup across the eight subdomain configurations in Table 2 (`L1490--1502`)
exceeds `18` (`152.92 / 8 = 19.115 > 18`, `line 1463`). -/
theorem tabSpaceAndFig5Entries_avg_speedup_gt_18 :
    (18 : ℝ) < (tabSpaceAndFig5Entries.map SubdomainBenchmarkEntry.speedup).sum /
      (tabSpaceAndFig5Entries.length : ℝ) := by
  rw [tabSpaceAndFig5Entries_def]
  norm_num

/-- Realistic planetary Earth parameters $(a = 6.371 \times 10^6\,\mathrm{m},
g = 9.81\,\mathrm{m}/\mathrm{s}^2, \Omega = 7.292 \times 10^{-5}\,\mathrm{s}^{-1})$. -/
noncomputable def earthSphericalParams : SphericalParams where
  radius := 6371000
  grav := 9.81
  omega := 7.292e-5

/-- Definitional unfolding of `earthSphericalParams`. -/
theorem earthSphericalParams_def :
    earthSphericalParams = { radius := 6371000, grav := 9.81, omega := 7.292e-5 } := by rfl

/-- Intended-domain non-vacuity witness for the continuous spherical SWEs at $\theta = \pi / 4$
with $(u, v, h) = (10, 5, 5000)$ on `earthSphericalParams`. -/
theorem earthSpherical_witness :
    let p := earthSphericalParams
    let θ := Real.pi / 4
    let u : ℝ := 10
    let v : ℝ := 5
    let h : ℝ := 5000
    0 < p.radius ∧ p.radius ≠ 0 ∧ 0 < p.grav ∧ 0 < p.omega ∧
      Real.cos θ ≠ 0 ∧ coriolisParam p θ ≠ 0 ∧ v ≠ 0 ∧ 0 < h ∧
      u * coriolisMetricU p θ u v + v * coriolisMetricV p θ u = 0 ∧
      u * coriolisMetricU p θ u v + v * coriolisMetricVPrinted p θ u ≠ 0 := by
  dsimp only
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcor : coriolisParam earthSphericalParams (Real.pi / 4) ≠ 0 := by
    rw [coriolisParam_def, earthSphericalParams_def]
    exact mul_ne_zero (by norm_num) hsin_pos.ne'
  have hc_pos :
      0 < coriolisParam earthSphericalParams (Real.pi / 4) +
        10 * Real.tan (Real.pi / 4) / earthSphericalParams.radius := by
    rw [coriolisParam_def, earthSphericalParams_def, Real.tan_pi_div_four]
    have ht1 : 0 < 2 * (7.292e-5 : ℝ) * Real.sin (Real.pi / 4) := mul_pos (by norm_num) hsin_pos
    have ht2 : (0 : ℝ) ≤ 10 * 1 / 6371000 := by positivity
    linarith
  refine ⟨by rw [earthSphericalParams_def]; norm_num,
    by rw [earthSphericalParams_def]; norm_num,
    by rw [earthSphericalParams_def]; norm_num,
    by rw [earthSphericalParams_def]; norm_num,
    hcos_pos.ne', hcor, by norm_num, by norm_num,
    coriolisMetric_energy_orthogonal earthSphericalParams (Real.pi / 4) 10 5,
    erratum_equV_printed_energy_ne_zero earthSphericalParams (Real.pi / 4) 10 5
      hc_pos.ne' (by norm_num) (by norm_num)⟩

/-- Intended-domain witness for `sweTendencyH_hasDerivAt_expand`: a uniform mid-latitude flow
$(u, v, h) \equiv (10, 5, 5000)$ on `earthSphericalParams` has nonzero spherical geometric height
tendency $+h v \tan(\pi / 4) / a = 25000 / 6371000$ at $(\lambda, \theta) = (0, \pi / 4)$. -/
theorem earthContinuity_witness :
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 10
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 5
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 5000
    (sweOperator earthSphericalParams u v h 0 (Real.pi / 4)).2.2 = (25000 : ℝ) / 6371000 ∧
      (sweOperator earthSphericalParams u v h 0 (Real.pi / 4)).2.2 ≠ 0 := by
  dsimp only
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hrad : earthSphericalParams.radius ≠ 0 := by rw [earthSphericalParams_def]; norm_num
  have hexp := sweTendencyH_hasDerivAt_expand earthSphericalParams
    (fun _ _ ↦ 5000) (fun _ _ ↦ 10) (fun _ _ ↦ 5) 0 (Real.pi / 4) 0 0 0 0 hrad hcos
    (hasDerivAt_const 0 5000) (hasDerivAt_const 0 10)
    (hasDerivAt_const (Real.pi / 4) 5000) (hasDerivAt_const (Real.pi / 4) 5)
  rw [sweOperator_def, sweTendencyH_def, hexp, earthSphericalParams_def, Real.tan_pi_div_four]
  constructor <;> norm_num

/-- Concrete non-degenerate `4 × 4` Turkel--Zwas grid witness at $\alpha = 0, p = 1, q = 1$. -/
theorem earthTurkelZwas_witness :
    let g : TurkelZwasGrid 4 4 :=
      { pStep := 1, qStep := 1, alpha := 0, sigmaLon := 1 / 6371000, sigmaLat := 1 / 6371000,
        radius := earthSphericalParams.radius, grav := earthSphericalParams.grav,
        omega := earthSphericalParams.omega,
        theta := fun j ↦ if j = 0 then Real.pi / 4 else Real.pi / 3 }
    let u : ZMod 4 → ZMod 4 → ℝ := fun _ _ ↦ 10
    let v : ZMod 4 → ZMod 4 → ℝ := fun _ _ ↦ 5
    let h : ZMod 4 → ZMod 4 → ℝ := fun _ _ ↦ 5000
    10 * turkelZwasU g u v h 0 0 + 5 * turkelZwasV g u v h 0 0 = 0 ∧
      turkelZwasH g u v h 0 0 = 0 ∧
      turkelZwasH g u v h 0 1 ≠ 0 ∧
      turkelZwasHPrinted g u v h 0 1 = 0 := by
  intro g u v h
  have hU : turkelZwasU g u v h 0 0 = 2 * coriolisMetricU g.toSphericalParams (g.theta 0) 10 5 := by
    rw [turkelZwasU_alpha_zero g u v h 0 0 rfl rfl]; simp [u, v, h]
  have hV : turkelZwasV g u v h 0 0 = 2 * coriolisMetricV g.toSphericalParams (g.theta 0) 10 := by
    rw [turkelZwasV_alpha_zero g u v h 0 0 rfl rfl]; simp [u, v, h]
  have hOrtho : 10 * turkelZwasU g u v h 0 0 + 5 * turkelZwasV g u v h 0 0 = 0 := by
    rw [hU, hV]; linarith [coriolisMetric_energy_orthogonal g.toSphericalParams (g.theta 0) 10 5]
  have htheta0 : g.theta 0 = Real.pi / 4 := by
    dsimp only [g]; split_ifs with hc
    · rfl
    · exact absurd rfl hc
  have htheta_ne : ∀ j : ZMod 4, j ≠ 0 → g.theta j = Real.pi / 3 := fun j hj ↦ by
    dsimp only [g]; split_ifs with hc
    · exact absurd hc hj
    · rfl
  have htheta1 : g.theta 1 = Real.pi / 3 := htheta_ne 1 (by decide)
  have htheta2 : g.theta (1 + 1 : ZMod 4) = Real.pi / 3 := htheta_ne (1 + 1) (by decide)
  have hthetaM1 : g.theta (-1 : ZMod 4) = Real.pi / 3 := htheta_ne (-1) (by decide)
  have hH0 : turkelZwasH g u v h 0 0 = 0 := by
    rw [turkelZwasH_alpha_zero g u v h 0 0 rfl rfl rfl]
    simp only [u, v, h, sub_self, mul_zero, zero_sub, zero_add]
    rw [htheta1, hthetaM1]; ring
  have hH1 : turkelZwasH g u v h 0 1 ≠ 0 := by
    rw [turkelZwasH_alpha_zero g u v h 0 1 rfl rfl rfl]
    have hsig : g.sigmaLat ≠ 0 := by dsimp only [g]; norm_num
    have hcos3 : Real.cos (Real.pi / 3) ≠ 0 := by rw [Real.cos_pi_div_three]; norm_num
    have hdiff : Real.cos (Real.pi / 3) - Real.cos (Real.pi / 4) ≠ 0 := by
      rw [Real.cos_pi_div_three, Real.cos_pi_div_four]
      have hsq : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    simp only [u, v, h, sub_self, mul_zero, zero_sub]
    rw [htheta0, htheta1, htheta2]
    have hfac : -(g.sigmaLat * (5000 / Real.cos (Real.pi / 3)) *
          (5 * Real.cos (Real.pi / 3) - 5 * Real.cos (Real.pi / 4))) =
        (-25000 * g.sigmaLat / Real.cos (Real.pi / 3)) *
          (Real.cos (Real.pi / 3) - Real.cos (Real.pi / 4)) := by ring
    rw [hfac]
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (by norm_num) hsig) hcos3) hdiff
  exact ⟨hOrtho, hH0, hH1, erratum_turkelZwasH_printed_alpha_zero_vanishes g u v h 0 1 rfl⟩

end BenchmarksAndWitnesses

end Papers.arxiv_2205_06649.ShallowWater
