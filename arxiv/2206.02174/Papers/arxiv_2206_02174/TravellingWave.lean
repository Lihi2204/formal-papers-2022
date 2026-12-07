module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.TravellingWave.GreenIdentity
public import Papers.arxiv_2206_02174.TravellingWave.RegularSolution
public import Papers.arxiv_2206_02174.TravellingWave.Velocity

/-!
# QGSW Green Representation and Translating Lamb Dipole Regular Solution

Umbrella module re-exporting the screened-Poisson Green representation, half-plane potential and
variational energy identities, Biot–Savart velocity and stationary transport equations, and
`Lᵖ`-regular weak solution theorem for the translating QGSW Lamb dipole from Shanfa Lai, Guolin
Qin, and Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic
Shallow-Water Equations* (`main.tex`, `arXiv:2206.02174v2`), proved
under standard Lean axioms:

- `Papers.«arxiv-2206.02174».TravellingWave.GreenIdentity`: whole-plane screened-Poisson Green
  representation `besselStreamWhole_eq_of_neg_laplacian_add_eq`, global Lamb dipole PDE
  `neg_laplacian_add_lambStreamFun_eq_oddExtendSecond`, cocompact gradient decay
  `tendsto_fderiv_lambStreamFun_cocompact`, whole-plane and half-plane potential identities
  `besselStreamWhole_oddExtendSecond_lambVorticity` and `besselPotentialHalfPlane_lambVorticity`,
  and positive variational energy `qgswEnergy_lambVorticity_eq` and `qgswEnergy_lambVorticity_pos`.
- `Papers.«arxiv-2206.02174».TravellingWave.Velocity`: Biot–Savart kernel integrability
  `integrable_qgswVelocityKernel`, odd-extended vorticity regularity and compact support
  (`continuous_oddExtendSecond_lambVorticity`, `hasCompactSupport_oddExtendSecond_lambVorticity`),
  Lamb dipole velocity formula `qgswVelocity_oddExtendSecond_lambVorticity`, and steady velocity
  asymptotics `(1.2)` (`\label{1.33}`, `lambVelocity`, `continuous_lambVelocity`,
  `tendsto_qgswVelocity_oddExtendSecond_lambVorticity_cocompact`, `tendsto_lambVelocity_cocompact`).
- `Papers.«arxiv-2206.02174».TravellingWave.RegularSolution`: weak stationary transport `(1.5)`
  (`\label{1.6}`, `stationary_transport_lambDipole`) and `Lᵖ`-regular solution verification
  (`translatingLambDipole`, `isLpRegularSolution_translating_lambDipole`).

All declarations live in `namespace Papers.«arxiv-2206.02174»`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`):
  - Section 1.1 (`(1.1)` / `\label{1.1}`), Section 1.2 (`(1.2)` / `\label{1.33}`, `(1.5)` /
    `\label{1.6}`, `(1.6)` / `\label{1.7}`, `(1.7)` / `\label{1.8}`), Section 1.3 (Definition `1.1`
    / `\label{def:1.3}`), and Section 3 (`\label{sect2}`, Lemma `3.5` / `\label{lm2.4}`, lines
    684–689).

## Formalization notes

None.
-/

public section
