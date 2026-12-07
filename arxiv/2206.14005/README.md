# Zero Energy States of Dirac Equation in $(2+1)$-Dimensional Curved Spacetime (`arXiv:2206.14005v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Zero energy states of Dirac equation in $(2+1)$-dimensional curved spacetime*
- **Author(s)**: Choon-Lin Ho, Pinaki Roy
- **Copyright**: Copyright © 2022 Choon-Lin Ho, Pinaki Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14005 (`arXiv:2206.14005v1`); DOI: https://doi.org/10.1142/S0217732322502340; arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This Lean 4 formalization covers every compiled mathematical definition, geometric derivation,
zero-energy eigensystem theorem, admissibility and non-normalizability criterion, periodic
degeneracy count, Cauchy-hypersurface normalization formula, and explicit Case 1 / Case 2 example
(including normalization constants and scaled probability densities shown in Figures 1 and 2) in
`HR_DCST_6.28__arXiv.tex` (`arXiv:2206.14005v1`).

All theorems are proved in `namespace Papers.arxiv_2206_14005` **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem`s.

## Formalization Notes

Three compiled mathematical discrepancies and four index/notation notes in
`HR_DCST_6.28__arXiv.tex` (`arXiv:2206.14005v1`) are documented
with explicit Lean 4 counterexamples and repaired statements (all Case-1 repairable; every
repaired theorem and all downstream consequences are proved under standard Lean axioms in
`namespace Papers.arxiv_2206_14005`):

1. **Missing factor of `2` in the curved Clifford relation**
   (Eq. (2), `HR_DCST_6.28__arXiv.tex:107`):
   - *Source text*: $\{\gamma^\mu, \gamma^\nu\} = g^{\mu\nu}$.
   - *Note*: Under the paper's flat-space convention $\{\bar\gamma^a, \bar\gamma^b\} = 2\eta^{ab}$
     (Eq. (4), `HR_DCST_6.28__arXiv.tex:121`) and $\gamma^\mu = \bar\gamma^a E_a^{\;\mu}$, the
     curved anticommutator is $2 g^{\mu\nu} I$ rather than $g^{\mu\nu} I$.
   - *Counterexamples & repair*: `Papers.arxiv_2206_14005.curvedGamma_anticomm_literal_false`,
     `Papers.arxiv_2206_14005.curvedGamma_anticomm_diag_literal_false`; repaired in
     `Papers.arxiv_2206_14005.curvedGamma_anticomm`.

2. **Spinor-branch multiplicity and boundary coalescence in the zero-energy degeneracy count**
   (Section 3, `HR_DCST_6.28__arXiv.tex:226`):
   - *Source text*: "Therefore the degeneracy of the zero energy state is given by
     $2\lfloor \frac{L\sqrt{k_v^2-M^2}}{2\pi}\rfloor +1$".
   - *Note*: The expression $2\lfloor R \rfloor + 1$ with $R = L\sqrt{k_v^2 - M^2}/(2\pi)$ counts
     admissible periodic integer momentum modes $m \in \mathbb{Z}$ ($k_y L = 2\pi m$). Each
     strict interior mode $k_y^2 + M^2 < k_v^2$ yields two linearly independent zero-energy spinor
     branches $\sigma = \pm 1$, whereas at the boundary $k_y^2 + M^2 = k_v^2$ ($\lambda_\sigma = 0$)
     the two branches coalesce ($\chi_{+1} = \chi_{-1}$). Thus, away from the trivial case
     $(M, k_v) = (0, 0)$, the true degeneracy is $1$ when $k_v^2 = M^2$,
     $2(2\lfloor R\rfloor + 1)$ when $M^2 < k_v^2$ and $R \notin \mathbb{Z}$, and
     $2(2\lfloor R\rfloor + 1) - 2$ when $M^2 < k_v^2$ and $R \in \mathbb{Z}$.
   - *Counterexample & repairs*: `Papers.arxiv_2206_14005.degeneracy_formula_counterexample`
     ($L = 2\pi, M = 0, k_v = 1/2$: momentum count is $1$ while true degeneracy is $2$); confirmed
     mode count `Papers.arxiv_2206_14005.periodic_mode_card_int_eq`, linear independence
     `Papers.arxiv_2206_14005.zeroEnergyState_family_linearIndependent`, and exact spinor
     degeneracy `Papers.arxiv_2206_14005.total_spinor_degeneracy_eq`.

3. **Missing square in the induced spatial Cauchy-hypersurface metric and determinant**
   (Section 3, `HR_DCST_6.28__arXiv.tex:233,237`):
   - *Source text*: $g_{ij} = \mathrm{diag}(-\Omega(x), -1)$ and $g_2 = \det(g_{ij}) = \Omega(x)$.
   - *Note*: Pulling back $ds^2 = \Omega(x)^2(dt^2 - dx^2) - dy^2$ (`HR_DCST_6.28__arXiv.tex:137`)
     to $x^0 = \mathrm{const}$ gives $g_{ij} = \mathrm{diag}(-\Omega(x)^2, -1)$ and
     $g_2 = \Omega(x)^2$, so $\sqrt{g_2} = \Omega(x)$ for $\Omega(x) > 0$. Equations (25)–(27)
     (`HR_DCST_6.28__arXiv.tex:243,255,266`) and Figures 1–2 use this corrected factor
     $\sqrt{g_2} = \Omega(x)$.
   - *Counterexamples & repairs*: `Papers.arxiv_2206_14005.literal_spatialMetric_eq_pullback_false`,
     `Papers.arxiv_2206_14005.literal_g2_cauchyNorm_ne_one`; repaired in
     `Papers.arxiv_2206_14005.spatialMetricMatrix_det_eq`,
     `Papers.arxiv_2206_14005.cauchyNormSq_zeroEnergyState`, and
     `Papers.arxiv_2206_14005.integral_scaledProbDensity_eq_one`.

4. **Index/notation notes**:
   - In Eq. (3) (second display line, `HR_DCST_6.28__arXiv.tex:115`), $E_a^{\;\mu} e_b^{\;\nu} g_{\mu\nu} = \eta_{ab}$ holds literally when $e_b^{\;\nu} = \eta_{bc} g^{\nu\rho} e^c_{\;\rho}$ (`vielbeinLowerUpper`, which equals $E_b^{\;\nu}$ whenever $\Omega(x) \neq 0$: `vielbeinLowerUpper_eq_invVielbein` and `invVielbein_mul_vielbeinLowerUpper_metric_eq_minkowski`), whereas pairing $E_a^{\;\mu}$ with the forward vielbein $e^b_{\;\nu}$ or $\eta$-lowered inverse vielbein fails (`mixed_vielbein_eq_minkowski_false`, `mixed_vielbein_eta_lowered_false`; intended inverse identity `invVielbein_mul_metric_eq_minkowski`).
   - Eq. (5) (second display line, `HR_DCST_6.28__arXiv.tex:126`) prints $\Gamma^\mu$ with an upper index for the lower-indexed spinor affine connection $\Gamma_\mu$ used in Eqs. (1) and (11).
   - Eq. (16) (`HR_DCST_6.28__arXiv.tex:194`) prints $W(x)$ in place of the conformal factor $\Omega(x)$ used in $V(x) = k_v \Omega(x)$ and Eq. (20).
   - Eq. (19) (`HR_DCST_6.28__arXiv.tex:211`) writes $\chi_\sigma \sim (1, i(\lambda_\sigma - k_y)/(M - k_v))^T$, which has a coordinate singularity at $M = k_v$; the regular polynomial scaling `zeroEnergySpinorAlt` extends smoothly across $M = k_v$ (`zeroEnergyMatrix_mulVec_zeroEnergySpinorAlt`).

## Module Map

- `Papers/arxiv_2206_14005.lean`: root module importing the complete formalization.
- `Papers/arxiv_2206_14005/Defs.lean`: Minkowski and curved spacetime metrics, vielbeins, Pauli
  and Dirac gamma matrices (`TauCeti.pauli`), Levi-Civita Christoffel symbols
  (`TauCeti.Manifold.christoffelSecondKind`), spinor connections, Dirac operators (`diracOpEM`,
  `diracOp`, `reducedDiracOp`), zero-energy eigensystem objects (`zeroEnergySpinor`,
  `zeroEnergySpinorAlt`, `ZeroEnergyModeIndex`), Cauchy probability densities, and conformal
  factor families.
- `Papers/arxiv_2206_14005/CurvedDirac.lean`: Pauli/Clifford algebra, vielbein and
  `vielbeinLowerUpper` identities, Christoffel and spin connection computation, equivalence
  between `diracOpEM`/`diracOp` and `reducedDiracOp`, separation of variables, and Section 2
  discrepancy counterexamples/repairs.
- `Papers/arxiv_2206_14005/ZeroEnergy.lean`: zero-energy matrix ODE reduction, eigenvector and
  solution proofs (both `zeroEnergySpinor` and `zeroEnergySpinorAlt`), non-integrability of the
  real branch, momentum admissibility bounds, $y$-periodic mode counts, linear independence of
  zero-energy families, exact spinor degeneracy, Cauchy-hypersurface normalization, and Section 3
  discrepancy counterexamples/repairs.
- `Papers/arxiv_2206_14005/Integrals.lean`: positivity, differentiability, divergence as
  $|x| \to \infty$, integrability, and exact improper integrals for $\Omega(x) = \omega x^{2n} + c$
  and $\Omega(x) = \cosh^n(\alpha x)$ (both unit-parameter and general-parameter forms for
  $n = 1, 2, 3$).
- `Papers/arxiv_2206_14005/Examples.lean`: end-to-end $(2+1)$-dimensional curved Dirac solution
  theorems, exact $y$-periodicity equivalence, Case 1 and Case 2 normalization constants
  $N_1, N_2, N_3$ (Eqs. (26)–(27)) and general-parameter extensions, scaled probability densities
  $P(x)$ and peak orderings (Figures 1–2), and a concrete six-state massive joint non-vacuity
  witness.
