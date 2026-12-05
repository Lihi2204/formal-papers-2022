module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.LambDipole.OdeUniqueness
public import Papers.arxiv_2206_02174.LambDipole.Profile
public import Papers.arxiv_2206_02174.LambDipole.Radius

/-!
# Explicit QGSW Lamb Dipole Profile, Radius Matching, PDE Verification, and ODE Uniqueness

Umbrella module re-exporting the construction and analysis of the explicit Lamb dipole for the
quasi-geostrophic shallow-water (QGSW) equations (`1 < λ`, `0 < W`) from Shanfa Lai, Guolin Qin,
and Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic
Shallow-Water Equations* (`main.tex`, `arXiv:2206.02174v1`):

- `Papers.«arxiv-2206.02174».LambDipole.Radius`: transcendental matching equation `(1.8)` /
  `(4.10)` (`\label{1.99}`, `\label{eq:3.12}`), Section 4 Remark `4.5` (`\label{remark:3.5}`)
  logarithmic barrier `lambW`, asymptotic divergence at `0⁺`, strict monotonicity, existence and
  uniqueness of `lambRadius lam ∈ (j_{1,1}/√(λ - 1), j_{2,1}/√(λ - 1))`, least-positive-root
  characterization, and `J₁(u) / u` Lyapunov bounds.
- `Papers.«arxiv-2206.02174».LambDipole.Profile`: explicit Lamb dipole stream function
  `lambStreamFun`, vorticity `lambVorticity`, radial profile `lambRadialProfile`, and
  mass-to-impulse ratio `lambVarRho`; `W`-scaling, `x₂`-odd symmetry, boundary vanishing on `∂Π`,
  positivity on `Π`, exact support characterization `0 < ω_L(x) ↔ ‖x‖ < lambRadius lam` on `Π`,
  exponential decay at infinity, global `C²` regularity, exact PDE `-Δ Ψ_L + Ψ_L = ω_L` on `Π`,
  `L¹ ∩ L²` integrability and positive impulse, and `0 < lambVarRho lam`.
- `Papers.«arxiv-2206.02174».LambDipole.OdeUniqueness`: radial ODE uniqueness theorem
  `radial_ode_uniqueness_lambDipole` (Section 4, Lemma `4.4`) and intended-domain non-vacuity
  check.

All declarations live in `namespace Papers.«arxiv-2206.02174»`.

## Main declarations

- **Radius and matching (`Radius`)**: `Papers.«arxiv-2206.02174».lambMatchingLHS`,
  `Papers.«arxiv-2206.02174».lambMatchingGap`, `Papers.«arxiv-2206.02174».lambW`,
  `Papers.«arxiv-2206.02174».hasDerivAt_lambW`,
  `Papers.«arxiv-2206.02174».tendsto_deriv_lambW_nhdsGT_zero`,
  `Papers.«arxiv-2206.02174».lambRadius`, `Papers.«arxiv-2206.02174».lambRadius_mem_Ioo`,
  `Papers.«arxiv-2206.02174».lambMatchingLHS_lambRadius`,
  `Papers.«arxiv-2206.02174».lambRadius_isLeast_pos_root`,
  `Papers.«arxiv-2206.02174».besselJOneDiv`, `Papers.«arxiv-2206.02174».abs_besselJOneDiv_lt_half`,
  `Papers.«arxiv-2206.02174».besselJOneDiv_lt_of_gt_zero_two_one`.
- **Dipole profile, PDE, and ODE uniqueness (`Profile`, `OdeUniqueness`)**:
  `Papers.«arxiv-2206.02174».lambCoeffA`, `Papers.«arxiv-2206.02174».lambRadialProfile`,
  `Papers.«arxiv-2206.02174».lambStreamFun`, `Papers.«arxiv-2206.02174».lambVorticity`,
  `Papers.«arxiv-2206.02174».lambVarRho`, `Papers.«arxiv-2206.02174».lambStreamFun_eq_mul_one`,
  `Papers.«arxiv-2206.02174».lambVorticity_eq_mul_one`,
  `Papers.«arxiv-2206.02174».lambStreamFun_reflect`,
  `Papers.«arxiv-2206.02174».lambStreamFun_boundary_eq_zero`,
  `Papers.«arxiv-2206.02174».lambStreamFun_pos_of_pos`,
  `Papers.«arxiv-2206.02174».lambVorticity_pos_iff`,
  `Papers.«arxiv-2206.02174».tendsto_lambStreamFun_cocompact`,
  `Papers.«arxiv-2206.02174».contDiff_lambStreamFun`,
  `Papers.«arxiv-2206.02174».neg_laplacian_add_lambStreamFun_eq_lambVorticity`,
  `Papers.«arxiv-2206.02174».memLp_one_lambVorticity`,
  `Papers.«arxiv-2206.02174».memLp_two_lambVorticity`,
  `Papers.«arxiv-2206.02174».setIntegral_impulse_lambVorticity_pos`,
  `Papers.«arxiv-2206.02174».lambVarRho_pos`,
  `Papers.«arxiv-2206.02174».radial_ode_uniqueness_lambDipole`,
  `Papers.«arxiv-2206.02174».lambRadialProfile_sub_satisfies_ode`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`):
  - Section 1.2, equations `(1.6)`–`(1.8)` (`\label{1.7}`, `\label{1.8}`, `\label{1.99}`), Section
    2 (`\label{sec1.5}`, Proposition `2.1` / `\label{thm1.2}`), Section 3 (`\label{sect2}`, line
    665), and Section 4 (`\label{sect3}`, Lemma `4.4` / `\label{lm3.4}`, equation `(4.10)` /
    `\label{eq:3.12}`, Remark `4.5` / `\label{remark:3.5}`).

## Formalization notes

None.
-/

@[expose] public section
