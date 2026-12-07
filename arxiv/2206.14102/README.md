# Korovkin-Type Theorems for Weakly Nonlinear and Monotone Operators (`arXiv:2206.14102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sorin G. Gal and Constantin P. Niculescu, *"Korovkin type theorems for weakly nonlinear and monotone operators"* (`arXiv:2206.14102v1`).

## Formalization Notes

The following statement and proof notes were encountered while formalizing Sorin G. Gal and
Constantin P. Niculescu, *"Korovkin type theorems for weakly nonlinear and monotone operators"*
(`arXiv:2206.14102v1`):

1. **Section 3, Theorem 3 (Altomare's functional theorem, `main.tex` lines 614–627)**:
   The displayed convergence equations include spatial evaluation notation `(x)` / `for x ∈ X` on
   scalar-valued functionals `T_n : E → ℝ`, and `f ∈ E` is implicit in `T_n(f)`. In
   `PointwiseAndAltomare.lean` (`tendsto_functional_of_isSublinear_of_monotone` and
   `tendsto_functional_of_isWeaklyNonlinear_of_monotone`), the statements are formulated directly on
   scalar functionals `T_n : E → ℝ` and functions `f : E`.

2. **Section 4, proof of Theorem 4 (convergence-in-measure Korovkin theorem, `main.tex` lines
   709–710)**:
   The proof step chooses a single rank `N` such that `‖f‖_∞ |T_n(1) - 1| ≤ α` holds uniformly on
   `X` for all `n ≥ N`, whereas `T_n(1) → 1` is only assumed in `μ`-measure. The theorem statement
   itself holds as written and is proved in `MeasureKorovkin.lean`
   (`tendstoInMeasure_of_isSublinear_of_monotone` and
   `tendstoInMeasure_of_isWeaklyNonlinear_of_monotone`) by bounding the measure of the superlevel
   set `{x ∈ X | ‖f‖_∞ |T_n(1)(x) - 1| ≥ α}` directly.

3. **Section 4, Theorem 5 (`L^p(μ)` Korovkin theorem, `main.tex` lines 815 and 840–889)**:
   The formalization makes explicit the local-finiteness hypothesis `[IsLocallyFiniteMeasure μ]`
   (implicit in the paper's use of `μ(K) < ∞` on the compact support `K` and density of
   `C_c(ℝ^N)` in `L^p(μ)`). In the proof, the pointwise expression `T_n(|g - g(x)|)(x)` varies the
   operator input with the evaluation coordinate `x` across an uncountable compact support `K`, and
   the constant `α = max_{x ∈ K} {pr_1(x), …, pr_N(x), 0}` does not bound `|pr_k(x)|` when
   coordinates on `K` take negative values. The theorem statement itself holds as written and is
   proved in `LpKorovkin.lean` (`tendsto_Lp_of_isSublinear_of_monotone` and
   `tendsto_Lp_of_isWeaklyNonlinear_of_monotone`) using a finite open cover of `K` together with
   `R = sup_{x ∈ K} ‖x‖`.

4. **Section 5, proof sketch of Theorem 6 (Lebesgue differentiation theorem, `main.tex` lines
   960–973)**:
   Passing from `L^1` approximation by continuous functions to full-sequence almost-everywhere
   convergence requires a maximal inequality rather than `L^1` convergence alone. Theorem 6 holds
   in full generality for sequences of centered boxes with comparable side lengths and is proved in
   `LebesgueDifferentiation.lean` (`tendsto_ae_boxAverage_of_comparable` and
   `tendsto_ae_boxAverage_open_of_comparable`) via the Vitali covering weak-`(1, 1)` maximal
   inequality.

5. **Section 5, Remark 7 (closing remark on variable-sign functions without translatability,
   `main.tex` lines 992–1004)**:
   - On `(0, 1)`, the positive-part truncated average operator
     `T_n f(x) = (R_n - r_n)⁻¹ max {∫_{r_n}^{R_n} f(x - y) dy, 0}` satisfies `T_n(-id)(x) = 0 ≠ -x`
     for every `x > 0` once `r_n, R_n → 0`, so it does not satisfy the test-function convergence
     hypothesis on `-pr_1` (`not_tendsto_posTruncAvgOp_neg_id` in `LebesgueDifferentiation.lean`).
   - More generally, whenever the origin has measure zero (`μ({0}) = 0`, and in particular on
     `(0, 1)` since `0 ∉ (0, 1)`), any sequence of sublinear and monotone operators converging on
     the `(2N + 2)`-element Euclidean Korovkin test set `{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}`
     automatically satisfies `T_n(-1) → -1` via the nonnegative test combination
     `-1 ≤ ‖ω‖⁻² (‖x - ω‖² - ‖ω‖²)` (`ω ≠ 0`) paired with `-T_n(1) ≤ T_n(-1)`. Shifting any bounded
     function `f` to `g = f + M · 1 ≥ 0` then yields `T_n(g) - M T_n(1) ≤ T_n(f) ≤ T_n(g) + M
     T_n(-1)` from subadditivity alone, so convergence holds for **all** variable-sign functions
     without translatability in almost-everywhere, in-measure, and `L^p(μ)` modes
     (`tendsto_ae_varSign_of_isSublinear_of_monotone_of_origin_null`,
     `tendsto_ae_varSign_openUnitInterval_of_isSublinear_of_monotone`,
     `tendstoInMeasure_varSign_of_isSublinear_of_monotone_of_origin_null`, and
     `tendsto_Lp_varSign_of_isSublinear_of_monotone_of_origin_null` in
     `VariableSignWithoutTranslatability.lean`).
   - When the origin lies in the domain and carries positive measure (`μ({0}) > 0`, for instance
     `μ = δ_0 + ℒ|_{[0, 1]}` on `[0, 1]`), the quadratic upper bound degenerates at `ω = 0` and
     genuine non-translatable sublinear monotone counterexamples exist in all three modes:
     `originPosBumpOp` on `C([0, 1], ℝ)` converges uniformly, `μ`-almost everywhere, and in
     `μ`-measure on `{1, ±pr_1, pr_1^2}` while failing both `μ`-a.e. and `μ`-measure convergence on
     `-1` (`not_tendsto_ae_originPosBumpOp_neg_one` and
     `not_tendstoInMeasure_originPosBumpOp_neg_one`), and `originPosLpOp` on `L^p([0, 1], μ)`
     (`1 ≤ p < ∞`) fixes `{1, ±pr_1, pr_1^2}` with operator norm at most `1` while failing to
     converge on `-1` (`not_tendsto_originPosLpOp_neg_one`).

6. **Section 6, Theorem 8 (Szász–Mirakjan–Kantorovich operators, `main.tex` lines 1121–1126)**:
   The parenthetical conclusion `(and thus it converges everywhere on [0, +∞))` does not hold for
   discontinuous functions in `ℛ_{loc,b}([0, ∞))` (for example, `1_{0}`). In
   `SzaszMirakjanKantorovich.lean`, `tendsto_szaszMirakjanKantorovich_of_continuousAt` establishes
   pointwise convergence at every continuity point of `f ∈ ℛ_{loc,b}([0, ∞))`, and
   `tendsto_ae_szaszMirakjanKantorovich` corrects the parenthetical conclusion to almost-everywhere
   convergence on `[0, ∞)`.

7. **Section 6, minor typographic conventions (`main.tex` lines 1032, 1113, and 1143)**:
   Line 1032 writes `K_{n, μ}^{(2)}` in place of the one-dimensional operator `K_{n, μ}^{(1)}`; line
   1113 writes `dx` for the integration variable `dt` inside `S_n`; and line 1143 writes `h(x)` for
   `f(x)` in the closing display for `S_{n, √ℒ}`.

8. **Section 7, Remark 11 (ambient Euclidean dimension for `X × S^1`, `main.tex` line 1179)**:
   For `X ⊆ ℝ^N` and `S^1 ⊂ ℝ^2`, the product `X × S^1` embeds into `ℝ^N × ℝ^2 = ℝ^{N+2}` (written
   `ℝ^{N+1}` in line 1179); formalized in `CircleAndCesaroExtensions.lean` via `prodCircleSet X` in
   `EuclideanSpace ℝ (Fin (N + 2))`.

## Source & Attribution

- **Title**: *Korovkin type theorems for weakly nonlinear and monotone operators*
- **Author(s)**: Sorin G. Gal, Constantin P. Niculescu
- **Copyright**: Copyright © 2022 Sorin G. Gal, Constantin P. Niculescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14102 (`arXiv:2206.14102v1`); arXiv `math.FA` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.
- **Namespace**: All paper declarations live inside `namespace Papers.arxiv_2206_14102` and are re-exported by `Papers/arxiv_2206_14102.lean`.
- **Canonical Carriers**: Built directly on Mathlib's `EuclideanSpace ℝ (Fin N)`, `MeasureTheory.Lp`, `BoxIntegral`, `ContinuousMap`, `BoundedContinuousFunction`, `unitInterval`, and three reusable `PaperLib` modules:
  - `PaperLib.Analysis.BoxIntegral.LebesgueCriterion`: Lebesgue's criterion characterizing Riemann integrability on compact boxes via boundedness and almost-everywhere continuity.
  - `PaperLib.Analysis.Normed.BanachLattice.SublinearOperator`: sublinear, translatable, weakly nonlinear, unital, comonotone, and comonotone-additive operators on ordered vector spaces and Banach lattices (`namespace BanachLattice`), including `BanachLattice.sublinearOpNorm`, Lipschitz continuity of monotone sublinear operators (`BanachLattice.IsSublinearOperator.lipschitzWith_of_monotone`), the Crandall–Tartar equivalence (`BanachLattice.monotone_iff_lipschitzWith_one_of_isTranslatable_of_unital`), and preservation under Cesàro means (`BanachLattice.IsWeaklyNonlinear.cesaroMean`).
  - `PaperLib.MeasureTheory.Capacity.ChoquetIntegral`: monotone and submodular capacities, concave distortions `sqrtMeasureCapacity`, asymmetric Choquet integration (`choquetIntegral`, `choquetSetIntegral`), subadditivity for submodular capacities (`choquetIntegral_add_le`), comonotone additivity, reduction to Lebesgue integration for measures, and closed-form/quadratic-sandwich evaluations on intervals for `√ℒ`.

## Section-to-Module Mapping

| Source Section (`arXiv:2206.14102v1`) | Lean Module (`Papers/arxiv_2206_14102/`) | Key Formalized Results |
| --- | --- | --- |
| **Section 2**: Preliminaries (lines 126–409) | `Preliminaries.lean` | `VectorSublattice`, `boundedAEContinuousSublattice` (`𝒜𝒞_b(X)`), `BoxIntegral.riemannSublattice` and `BoxIntegral.euclidRiemannSublattice` (`ℛ(K)` identified with `𝒜𝒞_b(K)`), `Metric.distFrom`, `EuclideanSpace.MemKorovkinTestSet` and `EuclideanSpace.MemPosConeKorovkinTestSet` with quadratic decompositions, and `conditionalAvgMaxOp`; re-exports **Lemma 1**, **Theorem 1**, and **Remark 1** from `PaperLib`. |
| **Section 3**: Almost everywhere convergence (lines 410–578) | `AlmostEverywhereKorovkin.lean` | Pointwise Korovkin inequalities and convergence (`tendsto_apply_*`, **Remark 4**), **Theorem 2** (`tendsto_ae_of_isSublinear_of_monotone`, `tendsto_ae_of_isWeaklyNonlinear_of_monotone`, and positive-cone reductions `tendsto_ae_posCone_*`), and **Corollary 1** (`tendsto_ae_euclidRiemannSublattice_*`). |
| **Section 3**: Pointwise/compact-uniform remarks & Altomare's theorem (lines 515–627) | `PointwiseAndAltomare.lean` | Non-necessity counterexample operator `quadPerturbOp` (**Remark 2**), pointwise and compact-uniform Korovkin theorems on `C_b(X)` (**Remark 3**: `tendsto_pointwise_cb_*`, `tendstoUniformlyOn_isCompact_cb_*`), and **Theorem 3** for functionals (`tendsto_functional_*`). |
| **Section 4**: Local convergence in measure (lines 629–684) | `LocalMeasureConvergence.lean` | `TendstoLocallyInMeasure`, subsequence characterization on `σ`-finite spaces (`exists_subseq_ae_tendsto_of_tendstoLocallyInMeasure`, `tendstoLocallyInMeasure_iff_forall_subseq_exists_ae`), and Bogachev's typewriter sequence (`typewriterSeq`). |
| **Section 4**: Korovkin theorem for convergence in measure (lines 685–764) | `MeasureKorovkin.lean` | **Theorem 4** (`tendstoInMeasure_of_isSublinear_of_monotone`, `tendstoInMeasure_of_isWeaklyNonlinear_of_monotone`), locally compact extension (**Remark 5**: `tendstoCompactInMeasure_*`), and non-necessity counterexample (**Remark 6**: `quadPerturbContinuousOp`). |
| **Section 4**: Korovkin theorem in `L^p`-spaces (lines 766–925) | `LpKorovkin.lean` | `continuousToLp`, `MemKorovkinTestSetLp`, and **Theorem 5** (`tendsto_Lp_of_isSublinear_of_monotone`, `tendsto_Lp_of_isWeaklyNonlinear_of_monotone`). |
| **Section 5**: Application to Lebesgue differentiation theorem (lines 926–1004) | `LebesgueDifferentiation.lean`, `VariableSignWithoutTranslatability.lean` | Vitali covering inequality (`volume_maximal_gt_le`), **Theorem 6** (`tendsto_ae_boxAverage_of_comparable`, `tendsto_ae_boxAverage_open_of_comparable`), 1D moment calculations, **Remark 7** analysis via `posTruncAvgOp` (`not_tendsto_posTruncAvgOp_neg_id`), automatic variable-sign convergence without translatability when `μ({0}) = 0` (`tendsto_ae_varSign_*`, `tendstoInMeasure_varSign_*`, `tendsto_Lp_varSign_*`), and repaired variable-sign counterexamples when `μ({0}) > 0` (`originPosBumpOp`, `originPosLpOp`). |
| **Section 6**: 1D Bernstein–Kantorovich operators (lines 1026–1056) | `BernsteinKantorovich.lean` | Bernstein weights & moments, `√ℒ`-Choquet null-invariance and Tonelli measurability, `bernsteinKantorovich1D` (`K_n^{(1)}`), exact test bounds, and **Theorem 7** (Lorentz: `tendsto_bernsteinKantorovich1D_of_continuousAt`, `tendsto_ae_bernsteinKantorovich1D`). |
| **Section 6**: 1D Bernstein–Kantorovich–Choquet operators (lines 1013–1075) | `BernsteinChoquet1D.lean` | `bernsteinKantorovichChoquet1D` (`K_{n,ν}^{(1)}`, equation `(6.1)`), reduction to `K_n^{(1)}` for `ν = ℒ`, weak nonlinearity/monotonicity/unitality for `ν = √ℒ`, and **Remark 8** pointwise/a.e. convergence on `ℛ([0, 1])` (`tendsto_bernsteinKantorovichChoquet1D_sqrtVolume_of_continuousAt`). |
| **Section 6**: 2D Bernstein–Kantorovich–Choquet operators (lines 1077–1105) | `BernsteinChoquet2D.lean` | Iterated 2D operator `bernsteinKantorovichChoquet2D` (`K_{n,ν}^{(2)}`), weak nonlinearity/monotonicity/unitality on `C([0, 1]^2)` and `ℛ([0, 1]^2)`, uniform bounds on `{1, ±pr_1, ±pr_2, pr_1^2 + pr_2^2}`, and **Remark 9** (equation `(6.2)`: `tendsto_bernsteinKantorovichChoquet2D_sqrtVolume_of_continuousAt`). |
| **Section 6**: Szász–Mirakjan–Kantorovich operators (lines 1107–1126) | `SzaszMirakjanKantorovich.lean` | Sublattices `ℛ_{loc,b}([0, ∞))` and `ℛ_{loc,2}([0, ∞))`, Poisson moments, `szaszMirakjanKantorovich` (`S_n`), closed-form evaluations on `{1, ±id, id^2}`, and **Theorem 8** (`tendsto_szaszMirakjanKantorovich_of_continuousAt`, `tendsto_ae_szaszMirakjanKantorovich`). |
| **Section 6**: Szász–Mirakjan–Kantorovich–Choquet operators (lines 1128–1145) | `SzaszMirakjanChoquet.lean` | `szaszMirakjanKantorovichChoquet` (`S_{n,√ℒ}`), weak nonlinearity/monotonicity/unitality on `ℛ_{loc,2}([0, ∞))`, quadratic sandwich bounds, and **Remark 10** (`tendsto_szaszMirakjanKantorovichChoquet_of_continuousAt`, `tendsto_ae_szaszMirakjanKantorovichChoquet`). |
| **Section 7**: Further results and comments (lines 1147–1218) | `CircleAndCesaroExtensions.lean` | **Theorem 9** on arbitrary linear subspaces `E ≤ C(S^1, ℝ)` for `T_n : E → C(S^1, ℝ)` in a.e., in-measure, and `L^p(μ)` modes (`tendsto_ae_unitCircle_*`, `tendstoInMeasure_unitCircle_*`, `tendsto_Lp_unitCircle_*`), **Remark 11** identifying `C(X × S^1, ℝ)` isometrically with `C_{2π}(X × ℝ)` (`continuousProdUnitCircleIsoPeriodicBCF`, `continuousProdCircleSetIsoPeriodicBCF`) and proving product Korovkin theorems in a.e., in-measure, and `L^p(μ)` modes (`tendsto_ae_prodCircle_*`, `tendstoInMeasure_prodCircle_*`, `tendsto_Lp_continuous_prodCircle_*`, `tendsto_Lp_prodCircle_*`), and **Cesàro convergence** corollaries (`tendsto_*_cesaroMean_*`). |
