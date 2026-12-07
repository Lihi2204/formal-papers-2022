# Quadratic First Integrals of Constrained Autonomous Conservative Dynamical Systems with Fixed Energy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Antonios Mitsopoulos and Michael Tsamparlis, *"Quadratic first integrals
of constrained autonomous conservative dynamical systems with fixed energy"*, `arXiv:2209.04700v1`
(*Symmetry* 14(9), 1870, 2022; DOI `10.3390/sym14091870`), carried out entirely under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on smooth finite-dimensional
pseudo-Riemannian manifolds (`ContMDiffNondegenerateMetric`).

## Source & Attribution

- **Title**: *Quadratic first integrals of constrained autonomous conservative dynamical systems with fixed energy*
- **Author(s)**: Antonios Mitsopoulos, Michael Tsamparlis
- **Copyright**: Copyright © 2022 Antonios Mitsopoulos, Michael Tsamparlis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04700 (`arXiv:2209.04700v1`); DOI: https://doi.org/10.3390/sym14091870; Symmetry 14(9), 1870 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Zero `sorry`s and zero axiomatized external theorems or open conjecture axioms.
- Every section of `arXiv:2209.04700v1` (`main.tex`) is formalized:
  - Sections 1–2 (`eq.cons1`–`eq.cons22.2`, `eq.2.2`–`eq.2.3`, Theorem 1 sufficiency, autonomous
    QFIs/LFIs `J₁`, `J₂`, and arbitrary-energy Killing-tensor specialization).
  - Section 3 (`sec.col.ckts2`: CKVs, HVs, symmetrized covariant derivatives/products of 1-forms,
    second-order KTs/CKTs, divergence-trace identities, and reducible/gradient constructions).
  - Section 4 (`sec.example1`: Euclidean 2D potentials at `E₀ = 0` for the homothetic vector case
    — Ermakov superintegrable potential and Newton–Cotes logarithmic spirals — and the special CKV
    case — harmonic/anharmonic circular orbits and time integrals).
  - Section 5 (`sec.theorem.geodesics`: Theorem 2 geodesic specialization, Proposition 3 null
    geodesics `E₀ = 0` with completeness, linear independence, and 4D Minkowski proper-CKT
    witnesses, and Proposition 4 non-null geodesics `E₀ ≠ 0` with completeness, linear
    independence, 4D Minkowski `ℓ > 0` proper-CKT witnesses, and 2D constant-curvature non-KT
    exponential witnesses).
  - Section 6 (`sec.example2`: 2D Lorentzian metric `γ_{ab} = f(x, y) [[0, 1], [1, 0]]`, curvature
    `eq.r1`, CKV/KV/CKT characterizations, Remark 1 flat coordinates for `f = x`, Section 6.1
    constant-curvature `f = k / (x + y)²` with LFI geodesic integration, Section 6.2 KV-free
    `f = -x³ e^y (x + e^y)` with Remark 2 lapse equivalence, and Section 6.3 integrable Lorentzian
    Toda metric).
  - Appendix (`sec.solution`: polynomial/exponential PDE reductions, Case I equal-degree extraction,
    parity decomposition and explicit `m = 0, 1, 2, 3` splits `eq.cons14`–`eq.cons17`, Case II
    finite zero-padding and mixed finite/exponential branches, and Case III exponential
    completeness `eq.cons18`–`eq.cons18.2` for both `λ ≠ μ` and `λ = μ`). In accordance with the
    source paper's direct-method Appendix proof (`main.tex:1005-1017`, `1216-1222`), completeness
    for Theorem 1, Theorem 2, Proposition 3, and Proposition 4 is proved across the paper's four
    time-dependence ansätze (`polyK₂`/`polyK₁`, `expK₂`/`expK₁`, and the two mixed
    polynomial/exponential combinations).
- Two minor product-rule omissions in the printed integrability conditions (`eq.cons7.1` at
  `main.tex:207` and `eq.cons11.5` at `main.tex:1034-1035`) are formally disproved on `E² \ {0}`
  and proved in repaired form; see [Formalization Notes](#formalization-notes). Downstream results are unaffected.

## Module Map

### Shared Geometry Foundation
- `PaperLib/Geometry/PseudoRiemannian/ConformalKillingTensor.lean`: conformal Killing vectors,
  homothetic vectors, symmetrized covariant derivatives/products of 1-forms, second-order Killing
  and conformal Killing tensors, trace/divergence formulas, and 4D Minkowski proper-CKT witnesses.

### Paper Formalization (`namespace Papers.arxiv_2209_04700`)
- `Papers/arxiv_2209_04700.lean`: root umbrella module exporting all 16 paper modules.
- `Papers/arxiv_2209_04700/Defs.lean`: constrained trajectories, total energy, smooth
  time-dependent tensors, direct-method PDE system `IsDirectQFISolution`, curve differentiation
  `hasDerivWithinAt_evalQuadraticForm`, and QFI families `qfiTypeOne`, `qfiTypeTwo`,
  `qfiExponential`.
- `Papers/arxiv_2209_04700/ConstrainedQFI.lean`: trajectory collineations (`eq.2.2`, `eq.2.3`),
  contractions (`eq.cons6.1`–`6.2`), repaired `eq.cons7.1` + `printed_eq_cons7_1_false`,
  `eq.cons7.2`, Theorem 1 sufficiency, arbitrary-energy KT specializations, and Section 2.1
  autonomous FIs `J₁`, `J₂`.
- `Papers/arxiv_2209_04700/ConstrainedQFICompleteness.lean`: Appendix polynomial ansätze
  `polyK₂`, `polyK₁`, `polyX`, `polyPsi`, `polyK₀`, CKT extraction, reduced PDEs
  `eq.cons11.1`–`eq.cons11.8`, repaired `eq.cons11.5`, and `printed_eq_cons11_5_false`.
- `Papers/arxiv_2209_04700/ConstrainedQFISameDegree.lean`: Appendix Case I (`m₁ = m₂ = m`)
  CKV/reducible-CKT extraction and recursion PDEs (`eq.cons12.1`–`eq.cons13.6`, `eq.qfim`).
- `Papers/arxiv_2209_04700/ConstrainedQFIDecomposition.lean`: Appendix Case I parity splits,
  explicit `m = 0, 1, 2, 3` splits (`eq.cons14`–`eq.cons17`), Case II finite zero-padding, and
  `theorem1_polynomial_completeness` / `theorem2_polynomial_completeness`.
- `Papers/arxiv_2209_04700/ConstrainedQFIExponential.lean`: Appendix Case III (`m₁ = m₂ = ∞`)
  completeness for `λ ≠ μ` and `λ = μ` (`eq.cons18`–`eq.cons18.2`) and mixed Case II
  finite/exponential completeness for Theorems 1 and 2.
- `Papers/arxiv_2209_04700/ConstrainedGeodesics.lean`: Section 5 constrained geodesics (`V = 0`),
  Theorem 2, Proposition 3 (`E₀ = 0`) with a 4D Minkowski proper-CKT witness, and Proposition 4
  (`E₀ ≠ 0`).
- `Papers/arxiv_2209_04700/ConstrainedGeodesicPropositions.lean`: bundled completeness wrappers for
  Propositions 3 and 4 directly from `IsDirectQFISolution`, linear independence
  (`LinearIndependent ℝ`) on the null and non-null velocity shells, 4D Minkowski `ℓ > 0` proper-CKT
  witnesses, and 2D constant-curvature non-KT exponential and independence witnesses.
- `Papers/arxiv_2209_04700/EuclideanPotentialsFrame.lean`: Section 4 polar/radial frame calculus on
  slit subdomains of `E²`.
- `Papers/arxiv_2209_04700/EuclideanPotentials.lean`: Section 4.1 homothetic vector case, Ermakov
  potential, and Newton–Cotes logarithmic spirals (`eq.cons.pot3`–`eq.cons.pot11.3`).
- `Papers/arxiv_2209_04700/EuclideanPotentialsSCKV.lean`: Section 4.2 special CKV case, circular
  orbits, and explicit quadrature (`eq.cons.pot12.1`–`eq.cons.pot15`).
- `Papers/arxiv_2209_04700/OffDiagConformalMetric.lean`: Section 6 Lorentzian metric
  `f(x, y) (dx ⊗ dy + dy ⊗ dx)`, Christoffel symbols, and scalar curvature `eq.r1`.
- `Papers/arxiv_2209_04700/OffDiagConformalSymmetries.lean`: Section 6 CKV/KV/CKT coordinate
  characterizations and QFI PDE reductions (`eq.2d3`–`eq.2d9`).
- `Papers/arxiv_2209_04700/OffDiagFlatMetric.lean`: Section 6 Remark 1 explicit flat coordinate
  diffeomorphism for `f(x, y) = x`.
- `Papers/arxiv_2209_04700/OffDiagConstantCurvature.lean`: Section 6.1 constant-curvature metric
  `f = k / (x + y)²`, LFI families, and explicit non-null geodesic integration (`eq.2d10`–`eq.2d31`).
- `Papers/arxiv_2209_04700/OffDiagIntegrableMetrics.lean`: Section 6.2 KV-free metric
  `f = -x³ e^y (x + e^y)` (including nonexistence of nontrivial KVs and Remark 2) and Section 6.3
  integrable Lorentzian Toda metric (`eq.2d32`–`eq.2d50`).

## Formalization Notes

- `main.tex:252`: the remark explaining `L_{(1)a}(\ell > 0)` in `eq.cons19.4` reads *"when `m > 0`"*,
  meaning `\ell > 0`; `IsTypeOneQFICondition.cond_G` uses `0 < ℓ`.
- `main.tex:262`: the footnote writes `X_{(0)ab} = X_{ab}` as a typographical subscript for
  `X_{(0)a} = X_a`.
- `main.tex:1005-1017, 1216-1222`: in line with the Appendix proof of
  `theorem.energy.constrained.systems`, completeness for Theorem 1, Theorem 2, Proposition 3, and
  Proposition 4 is proved under the source paper's four direct-method time-dependence ansätze
  (polynomial `polyK₂`/`polyK₁`, exponential `expK₂`/`expK₁`, and the two mixed
  polynomial/exponential combinations).
- `main.tex:1243, 1264`: in Case III (`\lambda \neq \mu` and `\lambda = \mu`), `G = const \equiv 0`
  is normalized to zero by absorbing the locally constant residual `expResidualG` into the conserved
  first integral; the Lean theorems `exp_subcase_ne`, `exp_subcase_eq`, and
  `theorem1_exponential_completeness` (and their Proposition 3–4 wrappers) retain the explicit
  `IsLocallyConstant` residual `expResidualG` in full generality without fixing the additive gauge.
- Sections `Conclusions` (`main.tex:989-1000`) and `Introduction` background summaries
  (`main.tex:92-174`, apart from the trajectory collineation identities `eq.2.2`–`eq.2.3` formalized
  in `ConstrainedQFI.lean`) contain historical overview and concluding remarks with no additional
  theorems.

### Printed Integrability Conditions (`eq.cons7.1` and `eq.cons11.5`)

Two minor product-rule omissions in the printed integrability conditions of `arXiv:2209.04700v1`
(`main.tex`) are disproved and proved in repaired form under
standard Lean axioms; both leave Theorem 1, Theorem 2, Propositions 3–4, and all examples in
Sections 4 and 6 intact.

- **Time–Space Integrability Condition (`eq.cons7.1`, `main.tex:207`)**:
  - **Compiled statement in `arXiv:2209.04700v1`**: equating mixed partials `K_{,[at]} = 0` from
    `eq.cons5.3` and `eq.cons5.4` prints
    `K_{a,tt} - 2 K_{ab,t} V^{,b} + (K_b V^{,b})_{,a} + 2(V - E_0)(\psi_{,a} - X_{a,t}) = 0`,
    omitting the product-rule term `+ 2 \psi V_{,a}` from differentiating `2(V - E_0)\psi` with
    respect to `q^a`.
  - **Formal disproof** (`Papers.arxiv_2209_04700.printed_eq_cons7_1_false` in
    `Papers/arxiv_2209_04700/ConstrainedQFI.lean`): on `E^2 \setminus \{0\}` (`puncturedPlane`)
    with `puncturedPlaneMetric`, `invSqPotential` `V(x, y) = (x^2 + y^2)^{-1}`, `E_0 = 0`,
    `K_{ab} = 0`, `K_a = (x, y)` (`radialOneForm`), `K = 0`, `\psi = 1`, and `X_a = 0`, all
    hypotheses of `IsDirectQFISolution` hold (`isDirectQFISolution_puncturedPlane`), while the
    printed LHS evaluates to `2 \psi V_{,a} \neq 0` at `(1, 0)`.
  - **Repaired identity** (`Papers.arxiv_2209_04700.IsDirectQFISolution.integrability_time_space`
    in `Papers/arxiv_2209_04700/ConstrainedQFI.lean`): adding `+ 2 \psi V_{,a}` yields
    `K_{a,tt} - 2 K_{ab,t} V^{,b} + (K_b V^{,b})_{,a} + 2(V - E_0)(\psi_{,a} - X_{a,t}) + 2 \psi V_{,a} = 0`.
- **Polynomial Time–Space Integrability Condition (`eq.cons11.5`, `main.tex:1034-1035`)**:
  - **Compiled statement in `arXiv:2209.04700v1`**: substituting `eq.cons8.1`–`eq.cons8.2` and
    `eq.cons9.1`–`eq.cons9.2` into the printed `eq.cons7.1` propagates the omission, leaving out
    `+ \frac{2}{n} V_{,a} \sum_{P=1}^{m_1} C_{(P)}{}^b{}_b t^{P-1}` and
    `+ \frac{2}{n} V_{,a} \sum_{M=0}^{m_2} L_{(M)}{}^b{}_{;b} t^M`.
  - **Formal disproof** (`Papers.arxiv_2209_04700.printed_eq_cons11_5_false` in
    `Papers/arxiv_2209_04700/ConstrainedQFICompleteness.lean`): the same `E^2 \setminus \{0\}`
    witness with `m_1 = m_2 = 0`, `C_{(0)} = 0`, and `L_{(0)a} = (x, y)` satisfies
    `IsDirectQFISolution` while the printed `eq.cons11.5` LHS is nonzero.
  - **Repaired identity and downstream impact**
    (`Papers.arxiv_2209_04700.poly_integrability_time_space` in
    `Papers/arxiv_2209_04700/ConstrainedQFICompleteness.lean`): including both
    `+ (2/n) V_{,a} C_{(P)}{}^b{}_b` and `+ (2/n) V_{,a} L_{(M)}{}^b{}_{;b}` yields the exact
    polynomial identity. As noted in `main.tex:1053`, the Appendix integrates `eq.cons11.4` directly
    into `eq.cons11.7` and differentiates `eq.cons11.7` in `eq.cons11.8` (`main.tex:1047-1051`),
    where both `+ (2/n) V_{,a}` terms are already present, so downstream proofs are unaffected.
