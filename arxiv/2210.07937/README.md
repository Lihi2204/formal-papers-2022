# Perturbation and bifurcation analysis of a gonorrhoea dynamics model with control (`arXiv:2210.07937v1`)

> **Important scope and refutation notice**: This formalization establishes that the main analytical claims in Section 3 (`Results`, lines 385–818) of `Bifurcation_paper_4.tex` (`arXiv:2210.07937v1`) — the claimed disease-free and endemic equilibrium formulas (`L389-414`), `Lemma` (compiled PDF: `Lemma 3.1`, `L416-454`), `Proposition 1` (PDF: `Proposition 3.2`, `L459-510`), `Proposition 2` (PDF: `Proposition 3.3`, `L527-625`), and `Theorem 1` (`thm1`; PDF: `Theorem 3.4`, `L660-818`) — do **not hold** under the paper's own standing assumptions. All sound model definitions, ODE conservation/dissipation laws, equilibrium and forward-solution non-vacuity witnesses, exact matrix inversions, characteristic-polynomial identities, and standard-Lean-axioms formal disproofs and counterexamples are proved in full; no conditional proofs of the claims that do not hold as stated are included (see `## Formalization Notes` and [`## Refuted Key Results`](#refuted-key-results)).

## Formalization Notes

Source: `Bifurcation_paper_4.tex` (`arXiv:2210.07937v1`, original English preprint).

All standing hypotheses of system `(3.9b)` (compiled PDF: `(2.1)`; positive model parameters $\sigma, \upsilon, \mu, \eta, \gamma, \alpha, \beta, \omega, \delta, \theta, k_1, k_2 > 0$ and $0 < f < 1$) are preserved in `Papers.arxiv_2210_07937.Params`, witnessed non-vacuously by `Papers.arxiv_2210_07937.standing_hypotheses_nonvacuous` (using `table1Params`) and by the explicit `k₂ < 1` endemic equilibrium and forward-solution witness `Papers.arxiv_2210_07937.k2_lt_1_endemic_equilibrium_witness`. Under these standing hypotheses, the following compiled claims in Section 3 (`Results`) of `Bifurcation_paper_4.tex` do not hold as stated and are formally refuted under standard Lean axioms in [`Papers/arxiv_2210_07937/RefutedResults.lean`](Papers/arxiv_2210_07937/RefutedResults.lean):

1. **Claimed Disease-Free Equilibrium (`Bifurcation_paper_4.tex:389`, lines 385–392, `arXiv:2210.07937v1`)**
   - *Source discrepancy*: The formula `(Q⁰, S⁰, L⁰, I⁰, R⁰, T⁰)` omits `(L⁰, I⁰, R⁰, T⁰) = (0, 0, 0, 0)` on the right-hand side and sets `S⁰ = (υ f σ + (μ + υ)(1 - f) σ) / ((μ + υ)(θ + μ))`. At `L = I = R = T = 0`, system `(3.9b)` (PDF `(2.1)`) satisfies `dI/dt = θ S (1 - k₂)` and `dS/dt = υ Q + (1 - f) σ - θ S (1 - k₂) - μ S`. Hence a disease-free equilibrium exists **if and only if** `k₂ = 1` (with `S⁰` denominator `(μ + υ) μ`, not `(μ + υ)(θ + μ)`). Because `θ > 0`, `claimedDFE p` is never an equilibrium for any `p : Params`, and for `table1Params` (`k₂ = 0.8`) no disease-free equilibrium exists at all.
   - *Formal disproof*: `Papers.arxiv_2210_07937.claimedDFE_never_equilibrium`, `Papers.arxiv_2210_07937.no_diseaseFreeEquilibrium_table1`, and `Papers.arxiv_2210_07937.isEquilibrium_isDiseaseFree_iff`.

2. **Claimed Endemic Equilibrium (`Bifurcation_paper_4.tex:397`, lines 393–414, `arXiv:2210.07937v1`)**
   - *Source discrepancy*: The stated coordinates `(Q*, S*, L*, I*, R*, T*)` contain missing control factors `(1 + k₁)`, `(1 + k₂)`, and `(1 - k₂)`, omit the factor `I` in `T*` and `R*`, mix `λ` and `θ`, and omit parentheses around denominators and numerators. Evaluated at `table1Params`, `mkState Q* S* L* I* R* T*` never satisfies `vectorField table1Params x* = 0` for any `(L*, I*)`.
   - *Formal disproof*: `Papers.arxiv_2210_07937.claimedEndemic_table1_not_equilibrium`.

3. **Lemma / PDF `Lemma 3.1` (`Bifurcation_paper_4.tex:416`, lines 416–454, `arXiv:2210.07937v1`)**
   - *Source discrepancy*: Line 417 states only a prose definition of bifurcation, and the proof (`L445–453`) drops the control factors `(1 + k₁)` and `(1 + k₂)` in `(4.4.16)–(4.4.17)` (PDF `(3.1)–(3.2)`) and incorrectly deduces two equilibrium branches `L = (0, θ I S / μ₁)` from the single linear equation `0 = θ I S - μ₁ L` (and similarly `I = (0, (β L + θ S (1 - k₂)) / μ₀)` from `0 = β L + θ S (1 - k₂) - μ₀ I`). When `θ, S, I > 0` and `k₂ < 1`, each linear equation has a unique nonzero root, and `(L, I) = (0, 0)` does not satisfy `dI/dt = 0`.
   - *Formal disproof*: `Papers.arxiv_2210_07937.refute_lemma_two_branches_L` and `Papers.arxiv_2210_07937.refute_lemma_two_branches_I`.

4. **Proposition 1 / PDF `Proposition 3.2` (`Bifurcation_paper_4.tex:459`, lines 459–510, `arXiv:2210.07937v1`)**
   - *Source discrepancy*: Setting `L = θ I S / μ₁ + ε L` and substituting into `dL/dt = θ I S - μ₁ L` leads to `L(t) = B e^{-μ₁ ε t}` (`star`, PDF `(3.3)`), which solves the controlled `L`-equation of `(3.9b)` at `I = 0` only when `μ₁ ε = A₁` (forcing `ε > 1`, not a small perturbation) and fails `|L(t)| → 0` as `|t| → ∞` whenever `B ≠ 0`. Moreover, the global controllability/extinction claim fails for system `(3.9b)`: whenever `k₂ < 1` (including `table1Params`), no forward solution of `(3.9b)` can converge as `t → ∞` to any disease-free state.
   - *Formal disproof*: `Papers.arxiv_2210_07937.refute_proposition1_abs_t_to_infty`, `Papers.arxiv_2210_07937.refute_proposition1_exponential_ode`, and `Papers.arxiv_2210_07937.refute_proposition1_no_dfe_convergence`.

5. **Proposition 2 / PDF `Proposition 3.3` (`Bifurcation_paper_4.tex:527`, lines 527–625 and Table 1 / `(4.5.4)` / PDF `(3.6)` lines 627–658, `arXiv:2210.07937v1`)**
   - *Source discrepancy*:
     1. The Van den Driessche–Watmough DFE requirement fails whenever `k₂ ≠ 1` because `dI/dt = θ S (1 - k₂) ≠ 0` at `L = I = 0`.
     2. In `Bifurcation_paper_4.tex:584`–`596`, the claimed inverse `V⁻¹` has an incorrect sign on entry `(2, 1)` (`-α(1+k₂)/(A₂(μ+ω))` instead of `+`) and an incorrect formula on entry `(2, 0)` (missing `A₂` in the `η(1 + k₁)` numerator term and in the denominator), so `V * claimedVInv ≠ 1` for all `p : Params`.
     3. In `Bifurcation_paper_4.tex:600`–`607`, entry `(0, 1)` of `F V⁻¹` is written as `θ S (1 - k₂) / A₂`, whereas the actual `(0, 1)` entry is `θ S / A₂`.
     4. The controls `(k₁, k₂)` do not guarantee `R_e < 1` or disease extinction: for any `k₁, k₂, S > 0`, `R_e > 1` holds for sufficiently large `θ`; and on `table1Params` with `S = 2000`, `R_e = 25000 / 513 > 48` (while the uncontrolled formula `(4.5.4)` / PDF `(3.6)` at `Bifurcation_paper_4.tex:654` evaluates to `209 / 3813 ≈ 0.0548 < 1`, differing from the printed `0.09700176367`).
   - *Formal disproof*: `Papers.arxiv_2210_07937.refute_proposition2_claimedVInv`, `Papers.arxiv_2210_07937.refute_proposition2_FVInv_entry01`, `Papers.arxiv_2210_07937.refute_proposition2_reproductionNumber_unbounded`, `Papers.arxiv_2210_07937.uncontrolledReproductionNumber_table1`, and `Papers.arxiv_2210_07937.table1_controlled_reproductionNumber_gt_one`.

6. **Theorem 1 / PDF `Theorem 3.4` (`thm1`, `Bifurcation_paper_4.tex:660`, lines 660–818, `arXiv:2210.07937v1`)**
   - *Source discrepancy*:
     1. `Bifurcation_paper_4.tex:685` states `ψ = (μ + γ + α(1 + k₂)) / β`, omitting the factor `A₁ = μ + β + η(1 + k₁)`, so `det J(ψ) ≠ 0` whenever `A₁ ≠ 1` (in particular at `table1Params`).
     2. `Bifurcation_paper_4.tex:699`–`709` rewrites `(3.9b)` by replacing `θ S I` with `ψ x₄`, removing the quadratic `(S, I)` nonlinearity (`a = 0`), and incorrectly evaluates `∂²f₃/(∂x₃ ∂ψ) = 1` (it is `0`, since `∂f₃/∂ψ = x₄`) to conclude `b = 1` and infer backward bifurcation even though `a = 0, b > 0` does not yield backward bifurcation.
     3. Backward bifurcation never occurs in system `(3.9b)`: for `k₂ ≠ 1` no disease-free equilibrium exists, and for `k₂ = 1` every non-negative equilibrium with `R_e(S⁰) ≤ 1` must be disease-free (`L = I = R = T = 0`).
   - *Formal disproof*: `Papers.arxiv_2210_07937.refute_thm1_paperClaimedPsi_not_singular`, `Papers.arxiv_2210_07937.refute_thm1_paperClaimedPsi_table1`, `Papers.arxiv_2210_07937.no_subthreshold_endemic_equilibrium_when_k2_one`, `Papers.arxiv_2210_07937.refute_thm1_no_backward_bifurcation`, `Papers.arxiv_2210_07937.not_isBifurcationPointAlong_subthreshold_nonneg`, `Papers.arxiv_2210_07937.table1_k2_one_subthreshold_witness`, and `Papers.arxiv_2210_07937.table1_joint_refutation_witness`.

## Source & Attribution

- **Title**: *Perturbation and bifurcation analysis of a gonorrhoea dynamics model with control*
- **Author(s)**: Louis Omenyi, Aloysius Ezaka, Henry O. Adagba, Friday Oyakhire, Kafayat Elebute, Akachukwu Offia, Monday Ekhator
- **Copyright**: Copyright © 2022 Louis Omenyi, Aloysius Ezaka, Henry O. Adagba, Friday Oyakhire, Kafayat Elebute, Akachukwu Offia, Monday Ekhator (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07937 (`arXiv:2210.07937v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2210_07937.lean`](Papers/arxiv_2210_07937/): root umbrella module exporting the formalization.
- [`Papers/arxiv_2210_07937/Defs.lean`](Papers/arxiv_2210_07937/Defs.lean): standing positivity assumptions (`Params`), the six-compartment `QSLIRT` ODE system `(3.9b)` (PDF `(2.1)`, `vectorField`), equilibrium and trajectory predicates, claimed/true disease-free equilibria, next-generation matrices `F`, `V`, `V⁻¹`, `reproductionNumber`, Table 1 parameters (`table1Params`), `standing_hypotheses_nonvacuous`, and Jacobian definitions (`paperJacobian`, `criticalPsi`, `paperClaimedPsi`).
- [`Papers/arxiv_2210_07937/ModelProperties.lean`](Papers/arxiv_2210_07937/ModelProperties.lean): sound differential, algebraic, and spectral properties of `(3.9b)` (PDF `(2.1)`):
  - Total population law `dN/dt = σ - μ N - γ I` (`hasDerivAt_totalPopulation`, `totalPopulation_deriv_le`).
  - Exact DFE classification: a disease-free equilibrium exists iff `p.k₂ = 1` (`isEquilibrium_isDiseaseFree_iff`, `trueDFEWhenK2One_nonneg_and_eq`).
  - Equilibrium trajectory producers (`isSolution_const_of_isEquilibrium`, `isForwardSolution_of_isSolution`, `isForwardSolution_const_of_isEquilibrium`) and an explicit `k₂ < 1` non-negative endemic equilibrium and forward-solution witness (`k2Lt1WitnessParams_equilibrium`, `k2Lt1WitnessParams_isForwardSolution`, `k2_lt_1_endemic_equilibrium_witness`).
  - Exact inverse `V * V⁻¹ = 1` (`nextGenV_mul_nextGenVInv`, `nextGenVInv_mul_nextGenV`), exact matrix `F V⁻¹` (`nextGenF_mul_nextGenVInv`), and characteristic polynomial `λ² (R_e - λ)` (`nextGen_det_sub_smul_eq`).
  - Exact Table 1 evaluations (`uncontrolledReproductionNumber_table1` for `(4.5.4)` / PDF `(3.6)`, `table1_controlled_reproductionNumber_gt_one`).
  - Exact determinant and critical null vectors of `paperJacobian` (`paperJacobian_det`, `paperJacobian_det_eq_zero_iff`, `paperJacobian_critical_eigenvectors`), and Fréchet differentiability of `vectorField` (`hasFDerivAt_vectorField`).
- [`Papers/arxiv_2210_07937/RefutedResults.lean`](Papers/arxiv_2210_07937/RefutedResults.lean): formal counterexamples for the Section 3 statements that do not hold as written, together with a bifurcation-locus obstruction theorem via `PaperLib.Analysis.Bifurcation.Basic`.
- `## Formalization Notes`: detailed line-by-line formalization notes.

## Refuted Key Results

Every refuted item below is formally disproved under all standing positivity hypotheses (`Params`) using standard Lean axioms only (see `## Formalization Notes` for mathematical details):

- **Disease-Free Equilibrium formula (`Bifurcation_paper_4.tex:389`, `arXiv:2210.07937v1`)**:
  Disproved by `Papers.arxiv_2210_07937.claimedDFE_never_equilibrium` (true for every `p : Params`) and `Papers.arxiv_2210_07937.no_diseaseFreeEquilibrium_table1` (no DFE exists at all for `table1Params`). See `## Formalization Notes`.
- **Endemic Equilibrium formula (`Bifurcation_paper_4.tex:397`, `arXiv:2210.07937v1`)**:
  Disproved by `Papers.arxiv_2210_07937.claimedEndemic_table1_not_equilibrium` (fails `vectorField table1Params x* = 0` for all `(L*, I*)`). See `## Formalization Notes`.
- **Lemma / PDF `Lemma 3.1` (`Bifurcation_paper_4.tex:416`, `arXiv:2210.07937v1`)**:
  Disproved by `Papers.arxiv_2210_07937.refute_lemma_two_branches_L` and `Papers.arxiv_2210_07937.refute_lemma_two_branches_I` (linear steady-state equations have unique nonzero roots rather than two branches `{0, ...}`, and `(L, I) = (0, 0)` violates `(4.4.17)` / PDF `(3.2)` for `k₂ < 1, S > 0`). See `## Formalization Notes`.
- **Proposition 1 / PDF `Proposition 3.2` (`Bifurcation_paper_4.tex:459`, `arXiv:2210.07937v1`)**:
  Disproved by `Papers.arxiv_2210_07937.refute_proposition1_abs_t_to_infty`, `Papers.arxiv_2210_07937.refute_proposition1_exponential_ode`, and `Papers.arxiv_2210_07937.refute_proposition1_no_dfe_convergence` (`|B e^{-μ₁ ε t}|` cannot vanish as `|t| → ∞` when `B ≠ 0`, the `(star)` ODE forces `ε > 1`, and no forward solution converges to any DFE when `k₂ < 1`). See `## Formalization Notes`.
- **Proposition 2 / PDF `Proposition 3.3` (`Bifurcation_paper_4.tex:527`, `arXiv:2210.07937v1`)**:
  Disproved by `Papers.arxiv_2210_07937.refute_proposition2_claimedVInv`, `Papers.arxiv_2210_07937.refute_proposition2_FVInv_entry01`, `Papers.arxiv_2210_07937.refute_proposition2_reproductionNumber_unbounded`, and `Papers.arxiv_2210_07937.table1_controlled_reproductionNumber_gt_one` (`claimedVInv` is not `V⁻¹`, `(F V⁻¹)₀₁ = θ S / A₂`, and arbitrary controls `k₁, k₂ > 0` still allow `R_e > 1`, e.g. `25000 / 513 > 1` on Table 1 with `S = 2000`). See `## Formalization Notes`.
- **Theorem 1 / `thm1` / PDF `Theorem 3.4` (`Bifurcation_paper_4.tex:660`, `arXiv:2210.07937v1`)**:
  Disproved by `Papers.arxiv_2210_07937.refute_thm1_paperClaimedPsi_not_singular`, `Papers.arxiv_2210_07937.refute_thm1_paperClaimedPsi_table1`, `Papers.arxiv_2210_07937.no_subthreshold_endemic_equilibrium_when_k2_one`, `Papers.arxiv_2210_07937.refute_thm1_no_backward_bifurcation`, `Papers.arxiv_2210_07937.not_isBifurcationPointAlong_subthreshold_nonneg`, `Papers.arxiv_2210_07937.table1_k2_one_subthreshold_witness`, and `Papers.arxiv_2210_07937.table1_joint_refutation_witness` (`paperClaimedPsi` omits `A₁` and fails singularity; and backward bifurcation never occurs in `(3.9b)`). See `## Formalization Notes`.

Downstream results not formalized (depend on refuted `Lemma`, `Proposition 1`, `Proposition 2`, and `thm1`): none — Section 4 (`Discussion of Results`) and Section 5 (`Conclusion`) contain only numerical plots (`AQS111`, `AQS222`, `CLIS`, whose interpretations rely on the refuted stability and bifurcation claims) and prose summary without additional mathematical lemmas or theorems.
