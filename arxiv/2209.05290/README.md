# On Spectral Measures and Convergence Rates in von Neumann's Ergodic Theorem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Moacir Aloisio, Silas L. de Carvalho, César R. de Oliveira, and Edson Souza**, *On spectral measures and convergence rates in von Neumann's Ergodic Theorem*, `arXiv:2209.05290` (2022 preprint; published in *Monatshefte für Mathematik*, 2024, DOI `10.1007/s00605-023-01928-w`).

## Formalization Notes

Formalization notes for Moacir Aloisio, Silas L. de Carvalho, César R. de Oliveira, and Edson Souza, *On spectral measures and convergence rates in von Neumann's Ergodic Theorem*, `arXiv:2209.05290` (`v2`, staged `2024-01-22` LaTeX source `sn-article.tex`, DOI `10.1007/s00605-023-01928-w`).

All counterexamples and amended statements below are proved under standard Lean axioms inside `namespace Papers.arxiv_2209_05290`.

---

### 1. Theorem 4 (Equation (4), `sn-article.tex` Lines 196–203 & 423–446)

#### Source Statement and Proof Step

For a unitary operator $U$ on a separable complex Hilbert space $\mathcal{H}$ and $0 \neq \psi \in \mathcal{H}$ satisfying $d^+_{\mu_{\psi - \psi^*}^U}(1) \leq 2$, Theorem 4 asserts both

$$
\liminf_{K \to \infty} \frac{\ln \bigl\|\frac{1}{K} \sum_{j=0}^{K-1} U^j \psi - \psi^*\bigr\|^2}{-\ln K} = d^-_{\mu_{\psi - \psi^*}^U}(1)
$$

(Eq. (3)) and

$$
\limsup_{K \to \infty} \frac{\ln \bigl\|\frac{1}{K} \sum_{j=0}^{K-1} U^j \psi - \psi^*\bigr\|^2}{-\ln K} = d^+_{\mu_{\psi - \psi^*}^U}(1)
$$

(Eq. (4)). Equation (3) and both upper bounds Eq. (9) ($\liminf \leq d^-$) and Eq. (10) ($\limsup \leq d^+$) hold unconditionally as stated. In the proof of the complementary inequality $\limsup \geq d^+$ for Eq. (4) (`sn-article.tex`, lines 423–436), given a sequence $(K_l)$ along which $\mu_{\psi - \psi^*}^U(S_{K_l}) \leq K_l^{\epsilon/2 - d^+}$ (Eq. (15)) and the divergence $\liminf_{K \to \infty} K^{2 + \epsilon/2} \mu_{\psi - \psi^*}^U(S_K) = \infty$, the text extracts a subsequence $(K_{l_m})$ of $(K_l)$ attaining the running maximum

$$
\max_{1 \leq j \leq K_{l_m}} j^{2 + \epsilon/2} \mu_{\psi - \psi^*}^U(S_j) = K_{l_m}^{2 + \epsilon/2} \mu_{\psi - \psi^*}^U(S_{K_{l_m}})
$$

(Eq. (17)). While an arbitrary real sequence diverging to $+\infty$ possesses infinitely many running-record indices in $\mathbb{N}$, those running-record indices need not intersect the prescribed sparse sequence $(K_l)$ on which $\mu_{\psi - \psi^*}^U(S_{K_l})$ is small: when spectral mass concentrates on widely separated dyadic scales, the Fejér-type kernel $\frac{1}{K^2} \bigl|\frac{\sin(K\theta/2)}{\sin(\theta/2)}\bigr|^2$ continues to pick up off-scale mass from larger-angle blocks at intermediate times $K_l$.

#### Separable Hilbert Space Counterexample (`Counterexamples.lean`)

On the separable complex Hilbert space $\mathcal{H} = L^2(\mathbb{T}, m_{\mathbb{T}})$ (`Lp ℂ 2 Circle.haarCircle`, `separableSpace_lp_two_haarCircle`) with the coordinate-multiplication unitary operator $U = M_z$ (`Circle.mulZUnitary`), `LacunaryDensity.lean` constructs a nonzero vector $\psi =$ `lacunaryCounterexampleVec` supported on the triply-exponentially separated dyadic angle blocks $(r_n, 2 r_n]$ with $r_n = 16^{-3^{n+1}}$ and block spectral mass $w_n = 4^{-3^{n+1}} = r_n^{1/2}$. Here $\psi^* = 0$, $d^-_{\mu_\psi^U}(1) = \tfrac{1}{2}$, and $d^+_{\mu_\psi^U}(1) = \tfrac{3}{2} \leq 2$, yet for every $K \geq 12288$,

$$
\Bigl\|\frac{1}{K} \sum_{j=0}^{K-1} U^j \psi - \psi^*\Bigr\|^2 \geq \frac{1}{3 \pi^2 K},
$$

so the upper logarithmic ergodic decay rate is at most $1 < \tfrac{3}{2} = d^+_{\mu_\psi^U}(1)$ (`counterexample_upper_ergodic_rate_eq_upperPointwiseExpAtOne`).

#### Amended Statements and Downstream Impact (`PointwiseExponents.lean`, `IrregularExponents.lean`)

- **Unconditional results**: `liminf_log_ergodicAvgOp_le_lowerPointwiseExpAtOne` (Eq. (9)), `limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne` (Eq. (10)), and `liminf_log_ergodicAvgOp_eq_lowerPointwiseExpAtOne` (Eq. (3)) hold unconditionally as stated.
- **Amended upper-rate identities**: `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_frequently_record` proves Eq. (4) under the running-record hypothesis Eq. (17), and `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_eq` proves Eq. (4) whenever $d^-_{\mu_{\psi - \psi^*}^U}(1) = d^+_{\mu_{\psi - \psi^*}^U}(1) \leq 2$ (which also yields Remark 3, `eventually_rpow_le_norm_sq_ergodicAvgOp_le_rpow_of_eq_pointwiseExpAtOne`).
- **Corollary 1 and Remark 7(ii) unaffected**: Although line 590 of `sn-article.tex` cites Eq. (4) when deducing $d^+_{\mu_{\psi - \psi^*}^U}(1) \geq 2$ for $\psi \in \mathcal{G}(U)$, that step requires only the upper bound Eq. (10) (`limsup ≤ d^+`), so Corollary 1 (`pointwiseExpAtOne_of_mem_ergodicIrregularSet`) and Remark 7(ii) (`isGδ_and_dense_koopmanUnitary_pointwiseExpAtOne`) hold unconditionally without additional hypotheses.

---

### 2. Theorem 8 (`sn-article.tex` Lines 454–456)

#### Source Statement

Quoting Theorem 1 of C. Badea and V. Müller (*Topology Appl.* **156**, 1381–1385, 2009), Theorem 8 states that if $L \in \mathcal{B}(\mathcal{H})$ satisfies $L^j \to 0$ in the weak operator topology and $1 \in \sigma(L)$, then for every positive null sequence $(a_j)_{j \geq 0}$ and every $\delta > 0$ there exists $\eta \in \mathcal{H}$ with $\|\eta\| < \sup_j \{a_j\} + \delta$ and $\mathrm{Re}\,\langle L^j \eta, \eta \rangle > a_j$ for all $j \geq 0$.

In Badea–Müller (2009, Theorem 1), the norm bound carries a square root on $\sup_j a_j$: $\|\eta\| < \sqrt{\sup_j a_j} + \delta$. Without the square root, evaluating at $j = 0$ ($L^0 = I$) forces $a_0 < \mathrm{Re}\,\langle \eta, \eta \rangle = \|\eta\|^2 < (\sup_j a_j + \delta)^2$, which fails whenever $a_0$ is small enough that $\sup_j a_j + \delta \leq \sqrt{a_0}$.

#### Separable Hilbert Space Counterexample (`Counterexamples.lean`)

On the separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`), the diagonal contraction $(D x)_k = \bigl(1 - \frac{1}{k + 2}\bigr) x_k$ (`ContinuousLinearMap.weakOrbitDiag`) satisfies $D^j \to 0$ in the weak operator topology and $1 \in \sigma(D)$, yet for $a_j = \frac{1}{4(j + 1)}$ ($\sup_j a_j = \frac{1}{4}$) and $\delta = \frac{1}{8}$ ($\frac{1}{4} + \frac{1}{8} = \frac{3}{8} \leq \frac{1}{2} = \sqrt{a_0}$), no vector $\eta \in \ell^2(\mathbb{N}, \mathbb{C})$ satisfies both $\|\eta\| < \sup_j a_j + \delta$ and $\forall j \geq 0,\; \mathrm{Re}\,\langle D^j \eta, \eta \rangle > a_j$ (`counterexample_weak_orbit_unsquared_norm_bound`).

#### Amended Statement and Downstream Impact (`WeakOrbit.lean`, `TypicalRates.lean`)

`exists_norm_lt_sqrt_iSup_add_and_re_inner_pow_gt` (derived from `ContinuousLinearMap.badea_muller_exists_weak_orbit_lower_bound_left`) proves the true square-root bound $\|\eta\| < \sqrt{\sup_j a_j} + \delta$ under standard Lean axioms. For $a_j = (j + 2)^{-\epsilon'}$ ($\epsilon' > 0$), one still has $\sqrt{\sup_j a_j} = 2^{-\epsilon'/2} < 1$, so choosing $\delta = 1 - 2^{-\epsilon'/2} > 0$ yields $\|\eta\| \leq 1$, leaving Lemma 3, Theorem 5, Corollary 1, and Theorem 6 completely unchanged.

---

### 3. Section 3.2 Claim (`sn-article.tex` Lines 505 & 511)

#### Source Statement

In the proof of Theorem 5, line 505 defines

$$
G^-(\epsilon) := \Bigl\{\psi \in \mathcal{H} \;\Big|\; \liminf_{K \to \infty} K^{2 - \epsilon} \Bigl\|\frac{1}{K} \sum_{j=0}^{K-1} U^j \psi - \psi^*\Bigr\| = 0\Bigr\}
$$

without the exponent $2$ on the norm, and the Claim on line 511 asserts that $G^+(\epsilon)$ and $G^-(\epsilon)$ are dense in $\mathcal{H}$ for every $\epsilon > 0$. By contrast, Theorem 5 (Eq. (6), line 237), line 521, and the proof's conclusion on line 574 all write $K^{2 - \epsilon} \bigl\|\frac{1}{K} \sum_{j=0}^{K-1} U^j \psi - \psi^*\bigr\|^2 = 0$.

When $0 < \epsilon \leq 1$, omitting the exponent $2$ changes the scaling from $K^{2 - \epsilon} O(K^{-2}) = O(K^{-\epsilon}) \to 0$ to $K^{2 - \epsilon} \|A_K \psi - \psi^*\| \geq K \|A_K \psi - \psi^*\|$: since $(U - I) A_K \psi = \frac{1}{K}(U^K \psi - \psi)$ has $\|U - I\| \leq 2$ and $\|U^K(\psi - \psi^*) - (\psi - \psi^*)\|^2 \to 2\|\psi - \psi^*\|^2$ when $L^K \to 0$ weakly, no vector $\psi \neq \psi^*$ can satisfy $\liminf_{K \to \infty} K^{2 - \epsilon} \|A_K \psi - \psi^*\| = 0$ for $\epsilon \leq 1$.

#### Separable Hilbert Space Counterexample and Repair (`Counterexamples.lean`, `TypicalRates.lean`, `IrregularExponents.lean`)

On $\mathcal{H} = L^2(\mathbb{T}, m_{\mathbb{T}})$ with $U = M_z$ (`Circle.mulZUnitary`), all hypotheses of Theorem 5 hold ($1$ is an accumulation point of $\sigma(U) = \mathbb{T}$ and $L^j = U^j \to 0$ weakly), yet for every $0 < \epsilon \leq 1$ the literal un-squared set equals $\{0\}$ and is not dense in $\mathcal{H}$ (`counterexample_unsquared_lowerFastSet_not_dense`). With the intended squared norm matching lines 237, 521, and 574 (`lowerFastSet`), `isGδ_lowerFastSet` and `dense_lowerFastSet` hold for every $\epsilon > 0$ (and for $G^+(\epsilon)$, both the squared `upperFluctSet` and literal un-squared `unsquaredUpperFluctSet` are dense $G_\delta$ sets).

## Source & Attribution

- **Title**: *On spectral measures and convergence rates in von Neumann's Ergodic Theorem*
- **Author(s)**: Moacir Aloisio, Silas L. de Carvalho, César R. de Oliveira, Edson Souza
- **Copyright**: Copyright © 2022–2024 Moacir Aloisio, Silas L. de Carvalho, César R. de Oliveira, Edson Souza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05290 (`arXiv:2209.05290v2`, 2022 preprint; staged `2024-01-22` LaTeX source `sn-article.tex`); published in *Monatshefte für Mathematik* (2024), DOI: https://doi.org/10.1007/s00605-023-01928-w
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks of `sn-article.tex` (`arXiv:2209.05290`) are formalized inside `namespace Papers.arxiv_2209_05290` and exported by `Papers/arxiv_2209_05290.lean` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved conjecture or preprint hypotheses.

Three statement discrepancies in the staged LaTeX manuscript are documented in `## Formalization Notes` alongside both compiling separable Hilbert space counterexamples (`Counterexamples.lean`) and sharp proved repairs:

1. **Theorem 4 (Eq. (4))**: Eq. (3) (identifying the lower logarithmic ergodic convergence rate with `d^-_{μ_{ψ - ψ^*}^U}(1)`), both unconditional upper bounds Eqs. (9)–(10), Remark 3, and Corollary 1 hold unconditionally as stated. However, the reverse inequality of Eq. (4) relies on extracting running-record indices (Eq. (17)) inside a sparse sequence, which need not exist in general (`counterexample_upper_ergodic_rate_eq_upperPointwiseExpAtOne` constructs a nonzero vector on `Lp ℂ 2 Circle.haarCircle` with `d^- = 1 / 2`, `d^+ = 3 / 2 ≤ 2`, and upper ergodic rate at most `1 < 3 / 2`). Eq. (4) is proved both under the record-subsequence condition Eq. (17) and whenever `d^- = d^+ ≤ 2`.
2. **Theorem 8 (quoting Badea–Müller 2009, Theorem 1)**: The printed norm bound `‖η‖ < sup_j a_j + δ` omits the square root of Badea–Müller's theorem (`counterexample_weak_orbit_unsquared_norm_bound` on `lp (fun _ : ℕ ↦ ℂ) 2`). The true bound `‖η‖ < √(sup_j a_j) + δ` is proved from first principles under standard Lean axioms and suffices without modification for Lemma 3, Theorem 5, Corollary 1, and Theorem 6.
3. **Section 3.2 Claim (`sn-article.tex`, lines 505 and 511)**: Line 505 displays `G^-(ε)` without squaring the norm (`liminf_{K → ∞} K^{2 - ε} ‖A_K ψ - ψ^*‖ = 0`), whereas lines 237, 521, and 574 use `‖A_K ψ - ψ^*‖^2`. For `0 < ε ≤ 1`, the literal un-squared set collapses to `{0}` and is not dense on `Lp ℂ 2 Circle.haarCircle` (`counterexample_unsquared_lowerFastSet_not_dense`), while the squared set `lowerFastSet` (as well as both squared and un-squared `G^+(ε)`) is a dense `G_δ` set.

## Module Architecture

### Reusable Operator-Theory Prerequisites (`PaperLib/`)

- `PaperLib.Analysis.Spectral.UnitaryCircle`: normalized Borel Haar probability measure `Circle.haarCircle`, unitary projection-valued spectral measure `ContinuousLinearMap.circleSpectralPVM` on `Circle`, eigenspace projections at singletons, `L¹` Riemann–Lebesgue decay on `Circle`, weak-operator decay on locally absolutely continuous Borel sets, accumulation-point persistence in deflated spectra, and `Circle.mulZUnitary`.
- `PaperLib.Analysis.InnerProductSpace.WeakOrbit`: uniform power boundedness and unit-disk spectral inclusion for weakly null operator powers, Hahn–Banach weakly null approximate fixed vectors, the Badea–Müller weak-orbit lower bound (`badea_muller_exists_weak_orbit_lower_bound`), square-root sharpness, and `ContinuousLinearMap.weakOrbitDiag` on `lp (fun _ : ℕ ↦ ℂ) 2`.

### Paper Formalization (`Papers/arxiv_2209_05290/`)

| Module | Contents |
|:--- |:--- |
| `SpectralErgodic.lean` | Half-open arcs `halfOpenArc`, angle pullback measure `argPullbackMeasure`, pointwise scaling exponents `lowerPointwiseExpAtOne` and `upperPointwiseExpAtOne`, ergodic averages `ergodicAvgOp`, fixed-point projection `invariantProj`, deflated operator `reducedUnitary`, irregular set `ergodicIrregularSet`, von Neumann's Ergodic Theorem (Theorem 1, Eq. (1)), von Neumann's Lemma (Lemma 1, Eq. (2)), and the spectral-gap rate `4 / (γ K)` (Theorem 2). |
| `KachurovskiiRates.lean` | Shrinking arcs `piDivArc`, small-angle lower bounds, `Real.log` positivity guards, Kachurovskii–Sedalishchev annulus telescoping (Lemma 2, Eq. (8)), Kachurovskii's `0 < α < 2` power-law equivalence (Theorem 3), and normalized Haar arc masses and exponents on `Circle`. |
| `PointwiseExponents.lean` | Unconditional upper bounds Eqs. (9)–(10), exact lower exponent identity Eq. (3), repaired upper exponent identities (Theorem 4, Eq. (4)), two-sided power-law envelope and critical `d = 2` logarithmic sharpness witness (Remark 3), and the `d = 1` Haar benchmark on `Circle.mulZUnitary`. |
| `KoopmanOperator.lean` | Koopman unitary operator `koopmanUnitary` of a measure-preserving measurable equivalence on `Lp ℂ 2 m`, constant functions `constLp`, closed zero-mean subspace `zeroMeanSubspace`, and `HasPurelyACKoopmanOnZeroMean`. |
| `BernoulliShift.lean` | Bilateral `(1 / 2, 1 / 2)` Bernoulli shift `bilateralBernoulliShift` on Cantor space `(ℤ → Bool, bilateralBernoulliMeasure)`, Walsh–Rademacher orthonormal basis `walshLp`, exact Haar spectral measure on nonempty Walsh characters, `hasPurelyACKoopmanOnZeroMean_bilateralBernoulliShift`, full unit-circle spectrum, and accumulation at `1`. |
| `TypicalRates.lean` | Repaired Badea–Müller bound (Theorem 8), slow ergodic decay witness (Lemma 3), `upperFluctSet` and `lowerFastSet`, dense `G_δ` genericity of `ergodicIrregularSet` (Theorem 5), weak-operator decay under spectral absolute continuity off `{1}` (Proposition 7), Koopman genericity (Theorem 6), and unconditional Bernoulli shift realization (Remark 7(i)). |
| `IrregularExponents.lean` | Un-squared `G^+(ε)` companion (`unsquaredUpperFluctSet`), pointwise scaling exponent gap `0 = d^- < 2 ≤ d^+` on `ergodicIrregularSet` (Corollary 1), and Koopman and bilateral Bernoulli shift specializations (Remark 7(ii)). |
| `LacunaryDensity.lean` | Separability of `Lp ℂ 2 Circle.haarCircle`, angle pullback of Haar measure, triply-exponential lacunary dyadic vector `lacunaryCounterexampleVec`, and exact pointwise scaling exponents `d^- = 1 / 2` and `d^+ = 3 / 2`. |
| `Counterexamples.lean` | Separable Hilbert counterexamples to un-square-rooted Theorem 8, unamended Eq. (4) in Theorem 4, and density of literal un-squared `G^-(ε)` in Section 3.2. |

## Source-to-Lean Result Index

| Source item (`sn-article.tex`) | Primary Lean declaration(s) |
|:--- |:--- |
| Theorem 1 (vNET, Eq. (1), lines 139–143) | `tendsto_ergodicAvgOp_invariantProj` |
| Theorem 2 (spectral gap, lines 149–153 & Appendix A.2) | `norm_ergodicAvgOp_sub_invariantProj_le_of_spectral_gap` |
| Lemma 1 (von Neumann's Lemma, Eq. (2), lines 157–161 & Appendix A.1) | `norm_sq_ergodicAvgOp_sub_invariantProj`, `norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin` |
| Theorem 3 (Kachurovskii, lines 173–185) | `exists_norm_sq_ergodicAvgOp_le_rpow_of_measure_halfOpenArc_le`, `exists_measure_halfOpenArc_le_rpow_of_norm_sq_ergodicAvgOp_le`, `exists_measure_halfOpenArc_le_rpow_iff_exists_norm_sq_ergodicAvgOp_le` |
| Theorem 4 (Eqs. (3)–(4), lines 196–203) | `liminf_log_ergodicAvgOp_eq_lowerPointwiseExpAtOne`, `limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne`, `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_frequently_record`, `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_eq`, `counterexample_upper_ergodic_rate_eq_upperPointwiseExpAtOne` |
| Remark 3 (lines 205–214) | `eventually_rpow_le_norm_sq_ergodicAvgOp_le_rpow_of_eq_pointwiseExpAtOne`, `exists_eq_two_pointwiseExpAtOne_and_not_eventually_le_inv_sq` |
| Theorem 5 (Eqs. (5)–(6), lines 231–240) | `isGδ_and_dense_ergodicIrregularSet` |
| Corollary 1 (lines 242–244) | `pointwiseExpAtOne_of_mem_ergodicIrregularSet`, `isGδ_and_dense_ergodicIrregularSet_and_pointwiseExpAtOne` |
| Theorem 6 (lines 283–292) | `isGδ_and_dense_ergodicIrregularSet_koopmanUnitary` |
| Remark 7(i)–(ii) (lines 294–301) | `isGδ_and_dense_ergodicIrregularSet_bilateralBernoulliShift`, `isGδ_and_dense_koopmanUnitary_pointwiseExpAtOne`, `isGδ_and_dense_bilateralBernoulliShift_pointwiseExpAtOne` |
| Proposition 7 (lines 305–306) | `tendsto_wot_reducedUnitary_of_ac_compl_one` |
| Lemma 2 (Eq. (8), lines 348–352) | `integral_sin_quotient_le_sum_piDivArc`, `norm_sq_ergodicAvgOp_sub_invariantProj_le_sum_piDivArc` |
| Theorem 8 (lines 454–456) | `exists_norm_lt_sqrt_iSup_add_and_re_inner_pow_gt`, `counterexample_weak_orbit_unsquared_norm_bound` |
| Lemma 3 (lines 458–462) | `exists_norm_le_one_liminf_rpow_mul_ergodicAvgOp_sq_eq_top` |
| Claim (Section 3.2, lines 501–511) | `dense_upperFluctSet`, `dense_unsquaredUpperFluctSet`, `dense_lowerFastSet`, `counterexample_unsquared_lowerFastSet_not_dense` |
