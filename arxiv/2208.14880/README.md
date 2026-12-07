# A counterexample to symmetry of $L^p$ norms of eigenfunctions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Gabriel Beiner, Nancy Mae Eagles, William Verreault, Runyue Wang
- **Source**: *A counterexample to symmetry of $L^p$ norms of eigenfunctions*, `arXiv:2208.14880v1` (`main.tex`)
- **Namespace**: `Papers.arxiv_2208_14880`

## Source & Attribution

- **Title**: *A counterexample to symmetry of $L^p$ norms of eigenfunctions*
- **Author(s)**: Gabriel Beiner, Nancy Mae Eagles, William Verreault, Runyue Wang
- **Copyright**: Copyright © 2022 Gabriel Beiner, Nancy Mae Eagles, William Verreault, Runyue Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14880 (`arXiv:2208.14880v1`); arXiv math.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

This formalization proves every result established in `main.tex` (`arXiv:2208.14880v1`) on the canonical flat Riemannian torus `(UnitAddTorus (Fin d), flatMetric d)` (`(ℝ / ℤ)^d`), using the Riemannian and parametric moment-calculus infrastructure in `PaperLib.Geometry.Riemannian.EigenfunctionSymmetry`, the trigonometric Maclaurin enclosures in `PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds`, and the scaled fixed-point interval arithmetic in `PaperLib.Data.Rat.Interval`:

1. **Unconditional proof of all main results**:
   - The 3-torus counterexample eigenfunction $\psi(x, y, z) = \sin(2\pi(x + y)) - \cos(2\pi(y - z)) - \sin(2\pi(x + z))$ with eigenvalue $8\pi^2$, global bounds $-3/2 \le \psi \le 3$, and exact $L^\infty$ norms $\Vert\psi_+\Vert_\infty = 3$ and $\Vert\psi_-\Vert_\infty = 3/2$.
   - Logarithmic-derivative identity and lower bound, monotonicity of $f(p) = \int \psi_+^{p-1} / \int \psi_+^p$ on $[1, \infty)$ and $g(q) = \int \psi_-^{q+1} / \int \psi_-^q$ on $[0, \infty)$, uniform bound $|g(q)| \le 3/2$ ($\Vert g\Vert_\infty \le 1.5$), and the strict-increase criterion for the $p$-moment ratio.
   - All six moment-ratio bounds $f(1) < 0.8$, $f(2) < 0.6$, $f(3) < 0.5$, $\Vert g\Vert_\infty \le 1.5$, $g(2) < 1.2$, and $g(3) < 1.3$, Proposition  ($\Vert\psi_+\Vert_p \ne \Vert\psi_-\Vert_p$ for $1 < p \le \infty$), and Main Theorem  on $\mathbb{T}^d$ for $d \ge 3$ (refuting `TauCeti.Manifold.HasAsymptoticLpEigenfunctionSymmetry` from Question  for $1 < p \le \infty$, contrasted with the affirmative $p = 1$ endpoint remark on closed connected Riemannian manifolds and flat tori).
2. **Exact reduction and kernel-verified quadrature for Section 3**:
   Instead of replaying the paper's $1500^3$ Python floating-point grid,  is proved unconditionally in Lean by a volume-preserving shear and periodic-symmetry reduction of the 3-torus integrals to monotone/antitone 1D angular moment integrals over $[0, 1/2]$, evaluated via certified Maclaurin Taylor bounds and a 49-node fixed-point integer interval quadrature certificate checked by kernel `decide`.
3. **Introductory background citations**:
   Historical external results cited purely for motivation in Section 1 — Donnelly–Fefferman (1988, Corollary 7.10, ), Jakobson–Nadirashvili (2002, $L^p$ quasi-symmetry theorem and the $p = \infty$ sphere remark), and Mart\'inez–Torres de Lizaur (2022, volume symmetry counterexample on $\mathbb{T}^d$, $d \ge 3$, and $d = 2$ symmetry theorem) — are unused in the paper's proofs and are not formalized. The paper also notes in Section 2 that general flat tori are quotients of $\mathbb{R}^d$ by lattices; this formalization works explicitly on the standard flat torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$.

## Module and Source Correspondence

All paper declarations live in `namespace Papers.arxiv_2208_14880`:

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §1 Question , $p = 1$ remark | `PaperLib.Geometry.Riemannian.EigenfunctionSymmetry`, `MainTheorem.lean` | `TauCeti.Manifold.HasAsymptoticLpEigenfunctionSymmetry`, `integral_eq_zero_closedManifold`, `eLpNorm_one_ratio_eq_one_closedManifold`, `hasAsymptoticLpEigenfunctionSymmetry_closedManifold_one`, `hasAsymptoticLpEigenfunctionSymmetry_flatTorus_one` |
| §2 $\psi$, eigenvalue $8\pi^2$, `lem:mono`, `eq:derivative` | `CounterexampleEigenfunction.lean` | `counterexamplePsi`, `isLaplaceEigenfunction_counterexamplePsi`, `antitoneOn_counterexampleF`, `monotoneOn_counterexampleG`, `lem_mono`, `abs_counterexampleG_le`, `hasDerivAt_counterexampleMomentRatio`, `deriv_counterexampleMomentRatio_ge`, `counterexampleMomentRatio_gt_one_of_add_lt_two` |
| §3 $\Vert\psi_-\Vert_\infty = 3/2$ | `CounterexampleEigenfunction.lean` | `neg_three_halves_le_counterexamplePsi`, `eLpNorm_top_counterexamplePsi_neg`, `eLpNorm_top_counterexamplePsi_pos` |
| §3 Shear, symmetry & 1D reduction | `TorusIntegralReduction.lean` | `shearEquiv`, `measurePreserving_shearEquiv`, `integral_comp_counterexamplePsi_eq`, `innerPosMoment_monoOn`, `innerNegMoment_antiOn` |
| §3 Closed-form inner moments & `[0, 1/6]` splits | `InnerMomentClosedForms.lean` | `innerPosMoment_eq_closedForm`, `innerTotalMoment_eq_innerPolyP`, `innerNegMoment_eq_sub`, `integral_neg_pow_two_eq`, `integral_neg_pow_three_eq`, `integral_neg_pow_four_eq` |
| §3 Taylor bounds & fixed-point interval arithmetic | `TrigIntervalArith.lean` | `sinT7_le_sin`, `sin_le_sinT9`, `cosT6_le_cos`, `cos_le_cosT8`, `cos_le_cosT12`, `cosT14_le_cos`, `quadScale`, `scaledScalePos`, `scaledScale`, `scaledDivPos`, `quadPIv`, `quadQIv`, `exactZeroToSixthIv` |
| §3 49-node Darboux quadrature certificate | `TrigQuadrature.lean` | `QuadNode`, `checkQuadNode_sound`, `checkQuadPartition_quadNodes`, `quad_moment_bounds` |
| §3 `lem:estimates` | `MainTheorem.lean` | `counterexampleF_one_lt`, `counterexampleF_two_lt`, `counterexampleF_three_lt`, `counterexampleG_two_lt`, `counterexampleG_three_lt`, `lem_estimates` |
| §2 `prop:counter` | `MainTheorem.lean` | `counterexampleF_add_counterexampleG_lt_two`, `eLpNorm_pos_div_neg_gt_one`, `eLpNorm_pos_ne_neg_counterexamplePsi`, `prop_counterexample_threeTorus` |
| §1 `thm:counter` ($d \ge 3$) & witness | `MainTheorem.lean` | `counterexampleLift`, `counterexampleSeq`, `isLaplaceEigenfunction_counterexampleSeq`, `exists_ne_counterexampleSeq`, `eLpNorm_counterexampleSeq_pos_div_neg_eq`, `thm_counterexample_flatTorus`, `not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus`, `not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus_real`, `witness_flatTorus_asymmetry_finThree` |
