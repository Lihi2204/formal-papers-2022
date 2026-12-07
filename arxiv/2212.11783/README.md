# Analytical and Numerical Relaxation Results for Models in Soil Mechanics (`arXiv:2212.11783v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and
corollaries from:

> Florian Behr, Georg Dolzmann, Klaus Hackl, and Ghina Jezdan,
> *Analytical and numerical relaxation results for models in soil mechanics*,
> `arXiv:2212.11783v1` (DOI: `10.1007/s00161-023-01225-9`).

All declarations are proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) inside the namespace
`Papers.arxiv_2212_11783.VariationalPlasticity`.

## Formalization Notes

During the formalization of Florian Behr, Georg Dolzmann, Klaus Hackl, and Ghina Jezdan,
*Analytical and numerical relaxation results for models in soil mechanics* (`arXiv:2212.11783v1`),
three algebraic discrepancies were identified between intermediate display equations in
`Behr_ea_2022.tex` and the exact variational identities proved in
the paper. All three are recorded below together with concrete counterexample theorems in Lean 4.

### 1. Omitted Kinematic-Hardening Backstress in Time-Incremental Plastic Update and Condensed Energy (Section 3, Eqs. (3.17) and (3.19))

- **Source location**: `Behr_ea_2022.tex`, Section 3, Eqs. (3.17) (lines 365–366) and (3.19)
  (lines 375–378).
- **Statement in source**: Given previous internal variables `(ε_{p,n}, p_n)`, trial deviatoric
  stress `s_tr = 2μ (dev ε - ε_{p,n})`, and yield threshold `ρ(tr ε)`, Eq. (3.17) writes
  `ε_p = ε_{p,n} + ⟨‖s_tr‖_F - ρ(tr ε)⟩ / (2μ + β) · s_tr / ‖s_tr‖_F`, and Eq. (3.19)
  substitutes this update into the incremental objective (dropping the constant `(β/2)‖ε_{p,n}‖_F^2`
  term noted on line 373) to write
  `ψ_cond = (K/2)(tr ε)^2 + μ‖dev ε - ε_{p,n}‖_F^2 + ρ(tr ε) p_n - (⟨‖s_tr‖_F - ρ(tr ε)⟩)^2 / (2(2μ + β))`.
- **Note**: Minimizing the time-incremental objective
  `(K/2)(tr ε)^2 + μ‖dev ε - ε_p‖_F^2 + ρ(tr ε) p_n + (β/2)‖ε_p‖_F^2 + ρ(tr ε)‖ε_p - ε_{p,n}‖_F`
  over symmetric trace-free `ε_p` produces the subdifferential condition
  `0 ∈ -2μ (dev ε - ε_p) + β ε_p + ρ(tr ε) ∂‖·‖_F(ε_p - ε_{p,n})`. Setting `Δε_p = ε_p - ε_{p,n}`,
  the effective deviatoric driving force is `w = 2μ (dev ε - ε_{p,n}) - β ε_{p,n}`, which includes
  the kinematic-hardening backstress `-β ε_{p,n}` (omitted in Eqs. (3.17) and (3.19)).
  Consequently, the exact minimizer is
  `ε_p = ε_{p,n} + ⟨‖w‖_F - ρ(tr ε)⟩ / (2μ + β) · w / ‖w‖_F`, and the exact condensed energy is
  `(K/2)(tr ε)^2 + μ‖dev ε - ε_{p,n}‖_F^2 + ρ(tr ε) p_n + (β/2)‖ε_{p,n}‖_F^2 - (⟨‖w‖_F - ρ(tr ε)⟩)^2 / (2(2μ + β))`.
  The printed formulas agree with the exact solution when `ε_{p,n} = 0` or `β = 0`, but violate
  incremental subdifferential optimality whenever `ε_{p,n} ≠ 0` and `β > 0`.
- **Lean formalization**:
  - `Papers.arxiv_2212_11783.VariationalPlasticity.exactPlasticUpdate_eq_paperPlasticUpdate15`
    and `Papers.arxiv_2212_11783.VariationalPlasticity.exactCondensedEnergy_eq_paperCondensedEnergy17_add`
    in [`IncrementalCondensation.lean`](Papers/arxiv_2212_11783/IncrementalCondensation.lean) establish the exact algebraic
    relation.
  - `Papers.arxiv_2212_11783.VariationalPlasticity.not_subdiff_paperPlasticUpdate15`,
    `Papers.arxiv_2212_11783.VariationalPlasticity.not_isMinimizer_paperPlasticUpdate15`, and
    `Papers.arxiv_2212_11783.VariationalPlasticity.exactCondensedEnergy_lt_paperCondensedEnergy17_add`
    verify on a concrete `3 × 3` symmetric strain tensor (`K = μ = 1`, `β = 2`, `p_n = 0`) that
    Eq. (3.17) violates the incremental subdifferential optimality condition (`7 / 8 < 1`).
  - `Papers.arxiv_2212_11783.VariationalPlasticity.relaxedEnergy3DHistory`,
    `Papers.arxiv_2212_11783.VariationalPlasticity.condensedEnergy1D_sub_history_eq_paperCondensedEnergy17`,
    `Papers.arxiv_2212_11783.VariationalPlasticity.condensedEnergy1D_sub_history_eq_exactCondensedEnergy`,
    `Papers.arxiv_2212_11783.VariationalPlasticity.relaxedEnergy3DHistory_le_paperCondensedEnergy17`,
    and `Papers.arxiv_2212_11783.VariationalPlasticity.relaxedEnergy3DHistory_le_exactCondensedEnergy_of_eq_zero`
    in [`ThreeDimExtension.lean`](Papers/arxiv_2212_11783/ThreeDimExtension.lean) formalize the
    general `(ε_{p,n}, p_n)` 3D formally relaxed energy of Section 6 Eq. (6.1) (using
    `‖dev ε - ε_{p,n}‖_F` and `+ ρ(tr ε) p_n` per line 694 of `Behr_ea_2022.tex`), algebraically
    recovering Eq. (3.19) (`paperCondensedEnergy17`) for all `(ε, ε_{p,n}, p_n)` and
    `exactCondensedEnergy` when `ε_{p,n} = 0` or `β = 0` (for `2μ + β ≠ 0`), and lower-bounding
    `paperCondensedEnergy17` for all `(ε, ε_{p,n}, p_n)` and `exactCondensedEnergy` when
    `ε_{p,n} = 0` (for `β > 0`).

### 2. Shear Scaling Mismatch Between 1D Condensed Energy Formulas (Section 4, Eqs. (4.5) and (4.7))

- **Source location**: `Behr_ea_2022.tex`, Section 4,
  Eq. (4.5) (lines 411–415) versus Eq. (4.7) (lines 425–429), under the dimensionless
  variables Eq. (4.6) (`y₁ = √(K / (2μ)) u'`, `y₂ = v' / 2`, `b = β / (2μ)`).
- **Statement in source**: Under the 1D displacement ansatz
  `(u_x, u_y, u_z) = (u(x), v(x) + y u'(x), z u'(x))` (giving `ε_{xx} = ε_{yy} = ε_{zz} = u'`,
  `ε_{xy} = ε_{yx} = v'/2`, `tr ε = 3 u'`, and `‖dev ε‖_F = |v'| / √2`, while Eq. (4.3) uses
  `ε_{xx} = u'` in the volumetric and yield terms), Eq. (4.5) writes (at `p_n = 0`)
  `ψ_cond = (K/2)(u')^2 + 2μ (v'/2 - ε_{p,n})^2 - (1 / (2(2μ + β))) (⟨2μ|v'/2 - ε_{p,n}| - ρ(u')⟩)^2`,
  while Eq. (4.7) substitutes Eq. (4.6) (`y₂ = v'/2`) to write
  `ψ_cond(y₁, y₂, ε_{p,n}, 0) = 2μ ((1/2) y₁^2 + (1/2)(y₂ - ε_{p,n})^2 - (1 / (2(b + 1))) (⟨|y₂ - ε_{p,n}| - r(y₁)⟩)^2)`
  (with line 431 then dropping the factor `2μ` to form `f^{(r)}(y₁, y₂)`).
- **Note**: Substituting `y₂ = v'/2` into Eq. (4.5) gives
  `2μ (y₂ - ε_{p,n})^2 = 2μ ((1/2)(v' - 2ε_{p,n}))^2`, whereas Eq. (4.7) has
  `2μ · (1/2)(y₂ - ε_{p,n})^2 = μ (y₂ - ε_{p,n})^2` — differing by `μ (v'/2 - ε_{p,n})^2` whenever `μ ≠ 0` and
  `v'/2 ≠ ε_{p,n}` because `‖dev ε‖_F = |v'| / √2` carries a factor of `1 / √2` rather than
  `1 / 2`. Minimizing the 3D free energy over the Frobenius dissipation constraint
  `√2 |ε_p - ε_{p,n}| ≤ p - p_n` (with `ε_{p,n} = 0` or `β = 0`, and `p_n = 0`) matches
  Eq. (4.7) (`2μ · f^{(r)}(y₁, y₂)`) identically under the `√2`-normalized coordinates
  `y₂ = v' / √2` and `z_n = √2 ε_{p,n}`.
- **Lean formalization**:
  - `Papers.arxiv_2212_11783.VariationalPlasticity.paperCondensedEnergy25_sub_paperCondensedEnergy27`
    and `Papers.arxiv_2212_11783.VariationalPlasticity.erratum2_eq25_ne_eq27` in
    [`OneDimModelProblem.lean`](Papers/arxiv_2212_11783/OneDimModelProblem.lean) prove that Eq. (4.5) minus
    Eq. (4.7) equals `μ (v'/2 - ε_{p,n})^2` and provide a concrete counterexample.
  - `Papers.arxiv_2212_11783.VariationalPlasticity.exactInfimum_freeEnergy1D_frob_eq_condensedEnergy`
    establishes exact agreement with Eq. (4.7) under `y₂ = v' / √2` and `z_n = √2 ε_{p,n}`.

### 3. Omitted Piecewise Sign Factor and Sign of `c₂ I` in 3D Relaxed Stress Tensors (Section 6, Eqs. (6.4) and (6.6))

- **Source location**: `Behr_ea_2022.tex`, Section 6, Eqs. (6.4) (lines 711–714) and (6.6)
  (lines 727–734).
- **Statement in source**: On `Y₂`, Eq. (6.4) differentiates
  `ψ_{2,rel}(ε) = (K/2)(tr ε)^2 + μ‖dev ε‖_F^2 - (4μ^2 / (2(2μ + β))) (‖dev ε‖_F - ρ₀(tr ε)/(2μ))^2`
  with respect to `ε` and writes
  `σ_{2,rel}(ε) = K(tr ε)I + 2μ dev ε - (4μ^2 / (2μ + β)) (c₂ / ‖dev ε‖_F) dev ε - (2μ√(βK) / (2μ + β)) c₂ I`,
  and on `Y₃`, Eq. (6.6) differentiates `ψ_{3,rel}(ε)` and writes
  `-(2μ√(βK) / (2μ + β)) c₂ I - (2μ√(βK) / (2μ + β)) c₃ I` for the two isotropic `c₂, c₃`
  terms (lines 731–734).
- **Note**: For `tr ε ∈ (ξ_min, ξ_max) \ {ξ_mid}` where `ξ_mid = (ξ_min + ξ_max) / 2`,
  `ρ₀(tr ε) = √(βK) ((ξ_max - ξ_min)/2 - |tr ε - ξ_mid|)` has derivative
  `ρ₀'(tr ε) = sign(ξ_mid - tr ε) √(βK)` (which equals `+√(βK)` on the left branch
  `tr ε < ξ_mid` and `-√(βK)` on the right branch `tr ε > ξ_mid`). By the chain rule,
  `- (4μ^2 / (2(2μ + β))) · 2 c₂ · (-(1/(2μ)) ρ₀'(tr ε) I) = + (2μ√(βK) / (2μ + β)) sign(ξ_mid - tr ε) c₂ I`
  and `- (2μβ / (2(2μ + β))) · 2 c₃ · ((1/β) ρ₀'(tr ε) I) = - (2μ√(βK) / (2μ + β)) sign(ξ_mid - tr ε) c₃ I`.
  Thus both isotropic `I` terms (`c₂` and `c₃`) in Eqs. (6.4) and (6.6) omit
  `sign(ξ_mid - tr ε)`, and Eq. (6.4) prints `-` instead of `+` in front of the `c₂ I`
  term on the left branch `tr ε < ξ_mid`.
- **Lean formalization**:
  - `Papers.arxiv_2212_11783.VariationalPlasticity.hasGradientAt_relaxedEnergy3D_Y2`,
    `Papers.arxiv_2212_11783.VariationalPlasticity.hasGradientAt_relaxedEnergy3D_Y3`, and
    `Papers.arxiv_2212_11783.VariationalPlasticity.relaxedStress3D_Y2_sub_paperStress3D_Y2_of_lt_mid`
    in [`ThreeDimExtension.lean`](Papers/arxiv_2212_11783/ThreeDimExtension.lean) establish the exact Fréchet gradients on
    both branches and prove that `relaxedStress3DY2` and the printed `paperStress3DY2` differ by
    `((4 * μ * √(β * K) / (2 * μ + β)) * c₂) • 1` when `tr ε < ξ_mid`.

## Source & Attribution

- **Title**: Analytical and numerical relaxation results for models in soil mechanics
- **Authors / Creators**: Florian Behr, Georg Dolzmann, Klaus Hackl, Ghina Jezdan
- **Source Identifier**: `arXiv:2212.11783` (`arXiv:2212.11783v1`),
  <https://arxiv.org/abs/2212.11783>, DOI: `10.1007/s00161-023-01225-9`
- **Copyright Notice**: Copyright © 2022 Florian Behr, Georg Dolzmann, Klaus Hackl, Ghina Jezdan
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original material and this
  adapted formalization are provided as-is without warranties of any kind.
- **Adaptation Notice**: This directory constitutes an
  AI-generated Lean 4 formalization adapted from `arXiv:2212.11783v1` (`Behr_ea_2022.tex`),
  translating the definitions, theorem statements, and proofs into Lean 4 and documenting three
  algebraic discrepancies in `## Formalization Notes`.
- **Non-Endorsement**: Neither the original authors nor any affiliated institutions endorse this
  formalization.

## Module Map

- [`VariationalPlasticity.lean`](Papers/arxiv_2212_11783/VariationalPlasticity.lean) (Sections 2 & 3, lines 183–316): symmetric
  trace-free tensor decomposition, cylindrical and pressure-dependent elastic domains, capped
  Drucker–Prager domain witness, associated vs. non-associated quasistatic evolution systems (with
  3D separation witness), Helmholtz free energy, stress tensor gradient, and positive-homogeneous
  indicator dissipation potentials.
- [`IncrementalCondensation.lean`](Papers/arxiv_2212_11783/IncrementalCondensation.lean) (Section 3, lines 317–383): radial sign
  subdifferential, Karush–Kuhn–Tucker rate optimality equivalence, dissipation distance triangle
  inequality, time-incremental dissipation minimization, closed-form plastic update and condensed
  energy, and counterexample witness for Eqs. (3.17) and (3.19).
- [`OneDimModelProblem.lean`](Papers/arxiv_2212_11783/OneDimModelProblem.lean) (Sections 4, 5 setup, & 7.1): Euclidean
  plane coordinate API, 1D ansatz kinematics and 3D Frobenius dissipation minimization, algebraic
  comparison of Eq. (4.5) vs. Eq. (4.7), admissible dissipation class `ℛ`, lower-envelope yield
  profile `r₀`, small-hardening condition (5.10), phase-plane regions `Y₀`, `Y₊`, `Y₋`,
  superlinear growth at infinity, and the concrete piecewise-quadratic Drucker–Prager benchmark
  `r_DP`.
- [`RelaxationCandidate.lean`](Papers/arxiv_2212_11783/RelaxationCandidate.lean) (Section 5, first half): Griewank–Rabier
  `(SG)` subgradient-tuple criterion, candidate supporting curves `(α_min^±, β_min^±)`,
  `(α_max^±, β_max^±)`, `(y_*^±, y_{* min}^±, y_{* max}^±)`, `(α_∞^±, β_∞^±)`, five-region
  phase-plane partition `Y₁`–`Y₄`, candidate relaxed energy `relaxedEnergy1D`, global continuity,
  and exact Fréchet gradient `relaxedEnergy1DGrad`.
- [`ConvexAnalysisAppendix.lean`](Papers/arxiv_2212_11783/ConvexAnalysisAppendix.lean) (Appendix A): local convexity and
  local subdifferentials, 1D `C¹` transition gluing (Lemma 2), differentiable
  union across a convex closure (Lemma 3), local convexity vs. local subgradients
  (Lemma 4), overlapping-interval and local-to-global gluing
  (Lemma 5, Lemma 6), and global convex minorant
  extension (Lemma 7) with a `C¹` non-vacuity witness.
- [`RelaxationTheorem.lean`](Papers/arxiv_2212_11783/RelaxationTheorem.lean) (Section 5, second half): global convexity of
  `relaxedEnergy1D`, two- and three-point laminate upper bound `f_c^{(r)} ≤ f_a` (for all `r ∈ ℛ`
  without assuming Eq. (5.10)), lower bound `f_a ≤ f^{(r₀)}`, main relaxation theorem (Theorem 1),
  independence corollary (Corollary 1), and the general Section 5 Remark invariance
  `convexEnvelopeOf_condensedEnergy_eq_min_rZero` (`f_c^{(r)} = f_c^{(min(r, r₀))}` for all
  `r ∈ ℛ` without Eq. (5.10)).
- [`ThreeDimExtension.lean`](Papers/arxiv_2212_11783/ThreeDimExtension.lean) (Sections 6, 7.1, & 8):
  3D formal relaxed energy with arbitrary history variables `relaxedEnergy3DHistory` (Eq. (6.1),
  with zero-history specialization `relaxedEnergy3D`), recovery of `paperCondensedEnergy17` for
  arbitrary `(ε, ε_{p,n}, p_n)` and `exactCondensedEnergy` when `ε_{p,n} = 0` or `β = 0`, global
  convexity (`convexOn_relaxedEnergy3DHistory_pZero` and `convexOn_relaxedEnergy3D`), piecewise
  domain formulas `Y₁`–`Y₄`, Fréchet gradient stress identities (including the signed derivatives in
  Eqs. (6.4) and (6.6)), guaranteed global lower bounds (`relaxedEnergy3DHistory_le_paperCondensedEnergy17`,
  `relaxedEnergy3DHistory_le_exactCondensedEnergy_of_eq_zero`, `relaxedEnergy3D_le_exactCondensedEnergy`),
  and 1D finite-element discrete energy `feEnergy1D` with global optimality of the affine nodal
  displacement.

## Scope

- Every numbered definition, lemma, proposition, theorem, and corollary in Sections 2–6, 7.1, 8,
  and Appendix A of `arXiv:2212.11783v1` is formalized and proved under standard Lean axioms.
- In Section 2, `Behr_ea_2022.tex` writes `π = -(1/3) tr σ` in prose (line 231) alongside
  `π Id + E` in Eq. (2.4); the Lean definitions `elasticSlice` and `IsQuasistaticNonAssoc`
  parameterize the spherical coordinate directly as the mean stress `π = (1/n) tr σ`.
- Section 7.2 reports numerical finite-element simulations (FEAP contour plots and
  load-displacement curves for a 2D square plate with a circular hole) rather than mathematical
  theorems, and is not part of the formal theorem corpus.
- Three minor algebraic omissions in intermediate display formulas of `arXiv:2212.11783v1` are
  recorded with concrete counterexamples and exact corrected identities in `## Formalization Notes`.
