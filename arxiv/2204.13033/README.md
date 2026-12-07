# Hypocoercivity and Hypocontractivity Concepts for Linear Dynamical Systems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor hypothesis discrepancies identified while formalizing the compiled
source `AAM-2022-HCIndex_rev.tex` (`arXiv:2204.13033v3`). In each case, the module listed below
includes a machine-checked counterexample to the literal statement together with a proof of the
sharp amended theorem under standard Lean axioms.

### 1. Proposition 2.12(b) (`AAM-2022-HCIndex_rev.tex`, lines 725–740)

- **Compiled statement**: For the $\varepsilon$-dependent system matrix $B = \varepsilon A + C$
  ($\varepsilon \in \mathbb{R}$) in $x'(t) = -B x(t)$, if $B = \varepsilon A + C$ is hypocoercive
  for $\varepsilon \neq 0$, then the short-time propagator Taylor coefficient $c = c_\varepsilon$
  in $\|e^{-B t}\|_2 = 1 - c t^{2 m_{HC} + 1} + \mathcal{O}(t^{2 m_{HC} + 2})$ satisfies
  $0 < \tilde{c}_2 \varepsilon^{2 m_{HC}} \le c_\varepsilon \le \tilde{c}_1 \varepsilon^{2 m_{HC}}$
  for constants $\tilde{c}_1, \tilde{c}_2 > 0$ independent of $\varepsilon \neq 0$.
- **Note**: In the cited Hamiltonian-dissipative setting ([AAC18]), $A$ is assumed
  skew-Hermitian ($A^{\mathsf{H}} = -A$) and $C$ is assumed Hermitian positive semidefinite
  ($C \ge 0$), hypotheses that are omitted from the statement of Proposition 2.12(b). Without those
  structural assumptions on $A$ and $C$, an accretive hypocoercive family $B_\varepsilon =
  \varepsilon A + C$ of constant positive index $m_{HC}(B_\varepsilon) = 1$ can have propagator norm
  $\|e^{-t B_\varepsilon}\|_2 = \|e^{-t C}\|_2$ and short-time coefficient
  $c_\varepsilon = c_0 > 0$ independent of $\varepsilon$: for
  $A = i I_2$ and $C = \begin{bmatrix} 0 & -1 \\ 1 & 1 \end{bmatrix}$, multiplying $e^{-t C}$ by
  the scalar unitary phase $e^{-i t \varepsilon} I_2$ leaves the spectral norm unchanged for all
  $\varepsilon \in \mathbb{R}$, so $c_\varepsilon \le \tilde{c}_1 \varepsilon^2$ fails as
  $\varepsilon \to 0$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2204_13033/ShortTimePropagator.lean`):
  - Counterexample: `Papers.arxiv_2204_13033.counterexample_prop_ode_short_b_unrestricted`
  - Amended statement (adding `Aᴴ = -A` and `C.PosSemidef`):
    `Papers.arxiv_2204_13033.prop_ode_short_b` (proving exact homogeneity
    `shortTimeDecayCoeff ((ε : ℂ) • A + C) = shortTimeDecayCoeff (A + C) * ε ^ (2 * m_HC)` and
    uniform positive two-sided bounds).

### 2. Lemma A.1 (`AAM-2022-HCIndex_rev.tex`, lines 2269–2333)

- **Compiled statement**: For skew-Hermitian $J \in \mathbb{C}^{n,n}$ and nonzero Hermitian
  $R \in \mathbb{C}^{n,n}$, the final sentence states that whenever $R$ is singular, the staircase
  partition has $s \ge 3$ blocks with $n_1 \ge n_2 \ge \cdots \ge n_{s-1} > 0$, $n_s \ge 0$, and
  full-row-rank subdiagonal blocks $J_{i,i-1}$ ($i = 2, \ldots, s - 1$).
- **Note**: When $R \neq 0$ is singular and $\ker(R)$ is $J$-invariant (for instance
  $J = \mathrm{diag}(0, i)$ and $R = \mathrm{diag}(1, 0)$ in $\mathbb{C}^{2,2}$), the off-diagonal
  coupling between $\ker(R)^\perp$ and $\ker(R)$ vanishes identically, so no unitary congruence can
  produce $s \ge 3$ blocks with $n_2 > 0$ and a full-row-rank block $J_{2,1}$. In this singular
  $J$-invariant case, the constructive algorithm terminates at the first step with $s = 2$ and
  decoupled trailing block size $n_2 = \dim \ker(R) > 0$ (whereas $s \ge 3$ holds precisely when
  $R$ is singular and $\ker(R)$ is not $J$-invariant).
- **Lean counterexample & amended theorem** (`Papers/arxiv_2204_13033/StaircaseForms.lean`):
  - Counterexample: `Papers.arxiv_2204_13033.counterexample_lem_sf_singular_invariant`
  - Amended statement (three-way classification of nonsingular $R$, singular $R$ with $J$-invariant
    $\ker R$, and singular $R$ with non-$J$-invariant $\ker R$):
    `Papers.arxiv_2204_13033.lem_staircase_jr` (together with
    `Papers.arxiv_2204_13033.IsJRStaircaseForm.cases` and
    `Papers.arxiv_2204_13033.isHypocoercive_and_index_of_isJRStaircaseForm`).

### 3. Lemma A.2 (`AAM-2022-HCIndex_rev.tex`, lines 2345–2399)

- **Compiled statement**: For unitary $U \in \mathbb{C}^{n,n}$ and nonzero semi-contractive
  Hermitian $Q \in \mathbb{C}^{n,n}$, there exists unitary $V$ placing $V Q V^{\mathsf{H}} =
  \mathrm{diag}(Q_1, I_{n_2}, \ldots, I_{n_s})$ with $n_1 \ge \cdots \ge n_{s-1} > 0$, $n_s \ge 0$,
  and contractive Hermitian $Q_1 \in \mathbb{C}^{n_1,n_1}$; moreover, if $Q$ is not contractive,
  then $s \ge 3$ with full-row-rank subdiagonal blocks $U_{i,i-1}$ ($i = 2, \ldots, s - 1$).
- **Note**: Three boundary conditions from the polar-decomposition setting $A_d = U Q$
  ($Q = (A_d^{\mathsf{H}} A_d)^{1/2} \ge 0$) are needed for the stated block form and step count:
  1. When $Q = I_n$ ($n \ge 1$), $Q$ is nonzero, positive semidefinite, and semi-contractive, but
     $V Q V^{\mathsf{H}} = I_n$ has no contractive top-left block $Q_1$ of positive size $n_1 > 0$.
  2. When $Q \neq 0, I_n$ is Hermitian and semi-contractive ($\|Q\|_2 \le 1$) but indefinite with
     eigenvalue $-1$ (for instance $Q = \mathrm{diag}(0, -1)$), unitary congruence preserves the
     eigenvalue $-1$, which can belong neither to a contractive block $Q_1$ ($\|Q_1\|_2 < 1$) nor
     to the identity blocks $I_{n_k}$; thus $Q \ge 0$ (matching polar factors) is required.
  3. When $Q \ge 0$ is semi-contractive, non-contractive, and $Q \neq I_n$, if $\ker(I - Q)$ is
     $U$-invariant (for instance $U = I_2$ and $Q = \mathrm{diag}(0, 1)$), the off-diagonal
     coupling vanishes and the staircase form terminates at $s = 2$ with $n_2 > 0$ rather than
     $s \ge 3$.
- **Lean counterexamples & amended theorem** (`Papers/arxiv_2204_13033/DiscreteStaircase.lean`):
  - Counterexamples:
    `Papers.arxiv_2204_13033.counterexample_lem_sfqu_identity`,
    `Papers.arxiv_2204_13033.counterexample_lem_sfqu_indefinite`, and
    `Papers.arxiv_2204_13033.counterexample_lem_sfqu_invariant`
  - Amended statement (assuming `Q.PosSemidef`, `IsSemiContractive Q`, and `Q ≠ 1`, with the
    sharp three-way classification of contractive $Q$, non-contractive $Q$ with $U$-invariant
    $\ker(I - Q)$, and non-contractive $Q$ with non-$U$-invariant $\ker(I - Q)$):
    `Papers.arxiv_2204_13033.lem_staircase_uq` (together with
    `Papers.arxiv_2204_13033.IsUQStaircaseForm.cases`,
    `Papers.arxiv_2204_13033.isHypocontractive_and_index_of_isUQStaircaseForm`, and
    `Papers.arxiv_2204_13033.isHypocontractive_and_index_of_isUPStaircaseForm`).

## Source & Attribution

- **Title**: *Hypocoercivity and hypocontractivity concepts for linear dynamical systems*
- **Author(s)**: Franz Achleitner, Anton Arnold, Volker Mehrmann
- **Copyright**: Copyright © 2022 Franz Achleitner, Anton Arnold, Volker Mehrmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13033 (`arXiv:2204.13033v3`, `AAM-2022-HCIndex_rev.tex`); DOI: https://doi.org/10.13001/ela.2023.7531; arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes `arXiv:2204.13033v3` (`AAM-2022-HCIndex_rev.tex`) in Lean 4 inside
`namespace Papers.arxiv_2204_13033`. All definitions, lemmas, propositions, theorems,
corollaries, concrete examples, and Appendix A staircase constructions are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or
unproved hypotheses.

Canonical matrix and operator carriers from `Mathlib`, `TauCeti`, and `PaperLib` are used
throughout: `Matrix n n ℂ`, `Matrix n n ℝ`, `EuclideanSpace ℂ n`, `Matrix.toEuclideanLin`,
`toEuclideanCLM (𝕜 := ℂ)`, `selfAdjointPart ℝ`, `skewAdjointPart ℝ`, `Matrix.IsHermitian`,
`Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.IsAccretive`, `Matrix.IsStrictlyAccretive`,
`Matrix.numericalRange`, `unitaryGroup n ℂ`, `orthogonalGroup n ℝ`, `NormedSpace.exp`, `CFC.sqrt`,
`LinearMap.singularValues`, `spectrum ℂ`, and `spectralRadius ℂ`.

Three minor hypothesis omissions in Proposition 2.12(b), Lemma A.1, and Lemma A.2 of
`arXiv:2204.13033v3` are documented in `## Formalization Notes` together with machine-checked `2 × 2`
counterexamples to the literal statements and proofs of the sharp amended theorems.

## Section-to-Module Mapping

| Source section (`AAM-2022-HCIndex_rev.tex`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §1, §2 preamble & §2.2 (ODE stability, logarithmic norm, hypocoercivity & shifted trajectory scaling) | `Papers/arxiv_2204_13033/Defs.lean` | `IsLinearODESolution`, `IsLyapunovStableODE`, `IsAsymptoticallyStableODE`, `IsSemiDissipative`, `IsStrictlyDissipative`, `spectralAbscissa`, `logarithmicNorm`, `IsHypocoercive`, `IsNegHypocoercive`, `hypocoercivityGram`, `hypocoercivityIndex`, `shiftedMatrix`, `shiftedHypocoercivityIndex`, `isLinearODESolution_neg_shiftedMatrix_iff` (§2.2, Eq. (2.20)), Remark 2.4 propagator bounds |
| §1, §3 preamble, §3.1, §3.3 & Appendix B (discrete-time definitions, Kalman definiteness & PBH equivalence) | `Papers/arxiv_2204_13033/KalmanDefiniteness.lean` | `IsLyapunovStableDDE`, `IsAsymptoticallyStableDDE`, `maxSingularValue`, `minSingularValue`, `IsContractive`, `IsSemiContractive`, `IsHypocontractive`, `hypocontractivityGram`, `hypocontractivityIndex`, `scaledMatrix`, `scaledHypocontractivityIndex`, `lem_definiteness` (Lemma B.1), `kalman_gramian_pbh_tfae`, `card_le_succ_mul_rank_of_posDef_kalmanGramianSum` |
| §2 preamble & §2.2 (continuous-time spectral, Kalman/PBH, and shifted characterizations) | `Papers/arxiv_2204_13033/ContinuousTime.lean` | `isAsymptoticallyStableODE_iff_isNegHypocoercive`, `isLyapunovStableODE_iff_re_nonpos_and_semisimple`, `isAsymptoticallyStableODE_and_not_isSemiDissipative_neg_nonCoerciveExampleB` (Example 2.3), `prop_border` (Proposition 2.6), `lem_hc_equivalence` (Lemma 2.7), `rem_fullB_equivalence` (Remark 2.8), `hypocoercivityIndex_le_finrank_ker`, `lem_mB_decomp` (Lemma 2.22), `ex_mSHC_unstable_properties` (Example 2.24), `cor_shc_equivalence` (Corollary 2.25) |
| §2.1 (linear transformations, Lyapunov inequality, inversion) | `Papers/arxiv_2204_13033/ContinuousTransformations.lean` | `conjTranspose_invariance`, `isHypocoercive_conj_iff`, `unitary_conj_invariance`, `pos_smul_invariance`, `isLyapunovStableODE_neg_iff_exists_posDef_lyapunov_nonneg`, `envelopeExample_properties` (Example 2.16), `congruenceExample_properties` (Example 2.17), `nonCoerciveExample_lyapunov_properties` (Example 2.18), `lemma_inversion` (Lemma 2.20) |
| §2 preamble & §2.2 (short-time propagator Taylor asymptotics & `ε`-scaling) | `Papers/arxiv_2204_13033/FiltrationGramian.lean`, `Papers/arxiv_2204_13033/ShortTimePropagator.lean` | `filtrationKer`, `filtrationLayer`, `rescaledLimitGram`, `schurComp`, `shortTimeDecayCoeff`, `prop_ode_short_a` (Proposition 2.12(a)), `counterexample_prop_ode_short_b_unrestricted`, `prop_ode_short_b` (Proposition 2.12(b), repaired), `cor_mB_shc_decay` (Corollary 2.26) |
| §3 preamble & §3.1 (discrete-time spectral stability, Stein equation, Example 3.4, singular-value bounds) | `Papers/arxiv_2204_13033/DiscreteTime.lean` | `isAsymptoticallyStableDDE_iff_isHypocontractive`, `isLyapunovStableDDE_iff_norm_le_one_and_semisimple`, `discreteLyapunovSeries`, `isAsymptoticallyStableDDE_iff_forall_posDef_discreteLyapunov`, `exampleDiscreteMatrix` (Example 3.4), `prop_ev_sv` (Proposition 3.5) |
| §3.1, §3.2 & §3.3 (hypocontractivity equivalences, polar decomposition, power bounds) | `Papers/arxiv_2204_13033/PolarDecomposition.lean` | `prop_semi_hypocontractive` (Proposition 3.8), `lem_mdhc_equivalence` (Lemma 3.10), `ds_a_semi_contractive_power_bounds` (Theorem 3.14), `prop_polar_decomposition_complex` & `prop_polar_decomposition_real` (Proposition 3.15), `prop_semi_hypocontractive_uq` (Proposition 3.16), `lem_mdhc_equivalence_hu` (Lemma 3.17), `lem_ma_scale` (Lemma 3.18), `ds_a_power_bounds` (Theorem 3.20) |
| §4 (Cayley and inverse Cayley transformations, defect bounds, index equality) | `Papers/arxiv_2204_13033/CayleyTransform.lean` | `cayleyTransformMatrix`, `invCayleyTransformMatrix`, `scaledCayleyTransformMatrix`, `lem_cayley` (Lemma 4.1 & Table 4.1), `hypocoercivityIndex_ge_card_sub_rank_div_rank`, `hypocontractivityIndex_ge_card_sub_rank_div_rank`, `rem_cayley_defect_lower_bounds` (Remark 4.2), `lem_cayley_inverse` (Lemma 4.3 & Table 4.1), `exists_norm_eq_one_neg_notMem_spectrum` (Remark 4.4), `thm_cayley_i` & `thm_cayley_ii` (Theorem 4.5) |
| §4 (concrete Cayley examples, Lyapunov bridge, scaled Cayley bounds) | `Papers/arxiv_2204_13033/ScaledCayley.lean` | `example_ode_hc2` (Example 4.7), `example_not_shift` (Example 4.8), `lem_lyapdc` (Lemma 4.9), `cor_sc_cayley` (Corollary 4.10) |
| Appendix A (continuous-time and discrete-time staircase forms) | `Papers/arxiv_2204_13033/StaircaseForms.lean`, `Papers/arxiv_2204_13033/DiscreteStaircase.lean` | `IsJRStaircaseForm`, `counterexample_lem_sf_singular_invariant`, `lem_staircase_jr` (Lemma A.1, repaired), `isHypocoercive_and_index_of_isJRStaircaseForm`, `IsUQStaircaseForm`, `counterexample_lem_sfqu_identity`, `counterexample_lem_sfqu_indefinite`, `counterexample_lem_sfqu_invariant`, `lem_staircase_uq` (Lemma A.2, repaired), `isHypocontractive_and_index_of_isUQStaircaseForm`, `isHypocontractive_and_index_of_isUPStaircaseForm` |
