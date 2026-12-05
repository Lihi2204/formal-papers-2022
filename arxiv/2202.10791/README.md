# Localization Operators On Discrete Modulation Spaces (`arXiv:2202.10791v2`)

## Formalization Notes

Source: Aparajita Dasgupta and Anirudha Poria, *Localization Operators On Discrete Modulation Spaces*, `main.tex` (`arXiv:2202.10791v2`, updated `2023-08-19`). Theorem numbers below follow the compiled LaTeX numbering in `main.tex:43-61`, where `Def`, `proposition`, `theorem`, and `remark` share a single per-section counter.

All counterexamples and disproofs below are formally proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical carriers of `Papers.arxiv_2202_10791`.

---

### 1. Identification of $M^p(\mathbb{Z}^n)$ with $\ell^p(\mathbb{Z}^n)$ (`main.tex:227`, `arXiv:2202.10791v2`)

- **Compiled claim**: `main.tex:227` remarks that *"For other $p$, the space $M^p(\mathbb{Z}^n)$ is not $\ell^p(\mathbb{Z}^n)$."*
- **Note**: On the discrete abelian group $\mathbb{Z}^n$, the dual group $\mathbb{T}^n$ is compact with Haar probability measure $1$. With the nonzero Schwartz window $g = \delta_0 \in \mathcal{S}(\mathbb{Z}^n)$, every tempered distribution $T \in \mathcal{S}'(\mathbb{Z}^n)$ has $V_{\delta_0} T(m, w) = T(\delta_m) e^{-2\pi i w \cdot m}$, so $|V_{\delta_0} T(m, w)| = |T(\delta_m)|$ is independent of $w \in \mathbb{T}^n$, yielding $\Vert T \Vert_{M^p_{\delta_0}(\mathbb{Z}^n)} = \Vert (T(\delta_m))_m \Vert_{\ell^p(\mathbb{Z}^n)}$. By window independence across all nonzero Schwartz windows $g \in \mathcal{S}(\mathbb{Z}^n)$, $M^p(\mathbb{Z}^n)$ coincides with $\ell^p(\mathbb{Z}^n)$ as a Banach space (with equivalent norms) for every $1 \le p \le \infty$. (This contrasts with $M^p(\mathbb{R}^n) \neq L^p(\mathbb{R}^n)$ for $p \neq 2$ on the non-compact dual group $\widehat{\mathbb{R}^n} = \mathbb{R}^n$.)
- **Formal refutation and characterization**: `Papers.arxiv_2202_10791.modSpace_eq_ellP_discrepancy` and `Papers.arxiv_2202_10791.modSpaceNorm_equiv` (`ModulationSpaces.lean`) prove for every $n \in \mathbb{N}$, $1 \le p \le \infty$, and nonzero $g \in \mathcal{S}(\mathbb{Z}^n)$ that `ModSpace n p ≃ₗᵢ[ℂ] ellP n p` and that a tempered distribution lies in $M^p_g(\mathbb{Z}^n)$ if and only if it is represented by an element of $\ell^p(\mathbb{Z}^n)$. All subsequent embeddings, duality, boundedness, and compactness theorems remain valid and are formalized in full.

---

### 2. Refutation of Theorem 5.2 on the Landau–Pollak–Slepian Operator (`main.tex:695-718`, `arXiv:2202.10791v2`)

- **Compiled claim**: Theorem 5.2 (`main.tex:695-718`, Section 5) states that for positive numbers $\Omega, T > 0$, window $g_1 = g_2 = |B_T|^{-1/2} \chi_{B_T}$, and symbol $\varsigma = \chi_{B_T \times B_\Omega}$,
  $$Q_{2T} P_\Omega Q_{2T} = \mathfrak{L}^{g_1, g_2}_\varsigma \qquad \text{on } \ell^2(\mathbb{Z}^n).$$
- **Note**: In the proof (`main.tex:720-762`, specifically `main.tex:742-747`), for a fixed shift $m \in B_T$, the sum $\sum_{k \in B_T} e^{-2\pi i k \cdot w} f(m + k)$ restricts $m + k$ to the shifted ball $m + B_T$, **not** to $B_{2T}$. For $T \ge 1$ and $n \ge 1$, each shifted ball $m + B_T$ is a strict subset of $B_{2T}$ (for example, $2 e_1 \in B_2$ belongs to $m + B_1$ only for the single shift $m = e_1$ out of the $2n + 1 \ge 3$ points of $B_1$). Consequently, $\mathfrak{L}^{g, g}_\varsigma$ is the uniform average of shifted compressions
  $$\mathfrak{L}^{g, g}_\varsigma = \frac{1}{|B_T|} \sum_{m \in B_T} Q_{m + B_T} P_\Omega Q_{m + B_T},$$
  which does not equal $Q_{2T} P_\Omega Q_{2T}$.
- **Formal disproof and non-vacuity witness**:
  - `Papers.arxiv_2202_10791.thm5_2_counterexample` (`LandauPollakSlepian.lean`): proves strictly under standard Lean axioms that for every $n \ge 1$, taking $T = 1$, $\Omega = 1/2$, $g = |B_1|^{-1/2} \chi_{B_1}$, and $\varsigma = \chi_{B_1 \times B_{1/2}}$,
    $$Q_{2 \cdot 1} P_{1/2} Q_{2 \cdot 1} \neq \mathfrak{L}^{g, g}_\varsigma.$$
    On $f = \delta_{2 e_1}$, `dualLpsOp_counterexample_inner` evaluates $\langle f, Q_2 P_{1/2} Q_2 f \rangle = \mathrm{vol}(B_{1/2}) > 0$, while `locOp_lps_counterexample_inner` evaluates $\langle f, \mathfrak{L}^{g,g}_\varsigma f \rangle = \frac{1}{2n + 1} \mathrm{vol}(B_{1/2})$.
  - `Papers.arxiv_2202_10791.thm5_2_counterexample_nonvacuous` (`LandauPollakSlepian.lean`): confirms all standing hypotheses hold jointly on these parameters.
- **Exact identity and degenerate regime**: `Papers.arxiv_2202_10791.locOp_lps_shifted_average_formula` proves the exact shifted-average formula above for all $T \ge 0$ and $\Omega \in \mathbb{R}$, and `Papers.arxiv_2202_10791.locOp_lps_eq_of_T_lt_half` proves that equality $Q_{2T} P_\Omega Q_{2T} = \mathfrak{L}^{g, g}_\varsigma$ holds when $0 \le T < 1/2$ (where $B_T = B_{2T} = \{0\}$).
- **Downstream impact**: None; Section 6 (Subsections 6.1–6.3) does not depend on Theorem 5.2 and is formalized in full.

## Source & Attribution

- **Title**: *Localization Operators On Discrete Modulation Spaces*
- **Author(s)**: Aparajita Dasgupta, Anirudha Poria
- **Copyright**: Copyright © 2022 Aparajita Dasgupta, Anirudha Poria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10791 (`arXiv:2202.10791v2`, staged source `main.tex`, updated `2023-08-19`); DOI: https://doi.org/10.1007/s43037-023-00286-x; *Banach Journal of Mathematical Analysis* 17(3): Paper No. 59, 28 pp. (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

This formalization verifies the sound definitions, propositions, theorems, and applications of `arXiv:2202.10791v2` in Lean 4 inside `namespace Papers.arxiv_2202_10791`, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms. (Note: in `main.tex:43-61`, `Def`, `proposition`, `theorem`, and `remark` share a single per-section counter; compiled LaTeX numbers below reflect this shared numbering alongside the source labels and line numbers.)

- One Section 3 remark (`main.tex:227`, asserting $M^p(\mathbb{Z}^n) \neq \ell^p(\mathbb{Z}^n)$ for $p \neq 2$) is clarified and refuted in [Formalization Notes](#formalization-notes) (Item 1) with an exact Banach isomorphism $M^p(\mathbb{Z}^n) \simeq \ell^p(\mathbb{Z}^n)$ for all $1 \le p \le \infty$.
- One key theorem — **Theorem 5.2** (`main.tex:695-718`, claiming $Q_{2T} P_\Omega Q_{2T} = \mathfrak{L}^{g_1, g_2}_\varsigma$) — is refuted as stated for every dimension $n \ge 1$ under all standing hypotheses; see **Refuted Key Results** below and [Formalization Notes](#formalization-notes) (Item 2). All other sections (Sections 1–4, Proposition 5.1, and Section 6 / Subsections 6.1–6.3) are formalized in full.

## Refuted Key Results

- **Theorem 5.2** (`main.tex:695-718`, `arXiv:2202.10791v2`): Claims that for $T > 0$, $\Omega > 0$, $g_1 = g_2 = |B_T|^{-1/2} \chi_{B_T}$, and $\varsigma = \chi_{B_T \times B_\Omega}$, the operator $Q_{2T} P_\Omega Q_{2T}$ equals $\mathfrak{L}^{g_1, g_2}_\varsigma$ on $\ell^2(\mathbb{Z}^n)$. Disproved strictly under standard Lean axioms for every $n \ge 1$ (at $T = 1$, $\Omega = 1/2$, tested on $f = \delta_{2 e_1}$) by `Papers.arxiv_2202_10791.thm5_2_counterexample`, with joint standing-hypothesis non-vacuity verified by `Papers.arxiv_2202_10791.thm5_2_counterexample_nonvacuous` (in `LandauPollakSlepian.lean`; see [Formalization Notes](#formalization-notes), Item 2). In addition, `Papers.arxiv_2202_10791.locOp_lps_shifted_average_formula` proves the exact shifted-average formula $\mathfrak{L}^{g,g}_\varsigma = |B_T|^{-1} \sum_{m \in B_T} Q_{m + B_T} P_\Omega Q_{m + B_T}$, and `Papers.arxiv_2202_10791.locOp_lps_eq_of_T_lt_half` verifies equality in the degenerate regime $0 \le T < 1/2$. Downstream impact: None — Section 6 (Subsections 6.1–6.3) is independent of Theorem 5.2 and is formalized in full.

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Defs.lean` | Sec 1 | Lattice $\mathbb{Z}^n$ (`Lat`), dual torus $\mathbb{T}^n$ (`Torus`), `ellP`, `ell2`, `phaseMeas`, `L2Torus`, Fourier transforms `fourierZn`/`fourierTn`/`fourierZnL2`, translation/modulation operators |
| `Schwartz.lean` | Sec 2, 4 | Schwartz spaces $\mathcal{S}(\mathbb{Z}^n)$ (`SchwartzSeq`), $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$ (`SchwartzPhase`), and tempered duals `SchwartzDual`, `SchwartzPhaseDual` |
| `STFT.lean` | Sec 2 | STFT (`stftFun`, `stftL2`, `stftDual`), discrete convolution identities (`stftFun_eq_discreteConv`, `stftFun_eq_discreteConv_tilde`), Proposition 2.1 (`prop2_1_orthogonality`, `prop2_1_plancherel`, `prop2_1_inversion`) |
| `ModulationSpaces.lean` | Sec 3 | Definition 3.1 discrete modulation space `ModSpace n p`, window independence (`modSpaceNorm_equiv`), Banach isomorphism `ModSpace.toEllP` (`modSpace_eq_ellP_discrepancy`), time-frequency shift invariance |
| `ModulationDensity.lean` | Sec 3 | STFT adjoint `stftAdjoint`, special window space `SchwartzCompactCoeff` ($\mathcal{S}_{\mathcal{C}}(\mathbb{Z}^n)$), $\mathcal{S}_{\mathcal{C}} \subseteq \mathcal{S}$, density in $M^1(\mathbb{Z}^n)$ |
| `ModulationProperties.lean` | Sec 3 | Minimality of $M^1$, inclusions $\mathcal{S} \subset M^1 \subset M^2 = \ell^2 \subset M^\infty \subset \mathcal{S}'$, $M^p \hookrightarrow \ell^p$ ($1 \le p \le 2$), $\ell^p \hookrightarrow M^p$ ($2 \le p \le \infty$), duality $(M^p)' \simeq M^{p'}$, Proposition 3.2 (`pro6`, `prop3_1_young`, `prop3_1_young_norm`) |
| `PhaseModes.lean` | Sec 4 | Phase-space Fourier modes, `PhaseEllP`, unconditional mode expansions on $\mathbb{Z}^n \times \mathbb{T}^n$ |
| `PhaseSTFT.lean` | Sec 4 | Phase-space time-frequency shifts and STFT on $\mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$ |
| `ModPhaseNorm.lean` | Sec 4 | Window-dependent $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ norms and window independence across nonzero Schwartz phase windows |
| `ModPhase.lean` | Sec 4 | Phase-space modulation space `ModPhase n p`, `ModPhase.toEllP`, embeddings `ModPhase.mono`, duality pairing `ModPhase.pairing`, finite-support approximation `ModPhase.exists_finset_approx` |
| `ModPhaseProduct.lean` | Sec 4.1, 4.3 | Phase-space function realization `ModPhase.toPhaseFun`, `ModPhase.toPhaseLpOne`, `PhaseLp.toModPhaseInf`, STFT product estimate `stftProdModPhase` ($V_{g_1} f \cdot \overline{V_{g_2} h} \in M^1$) |
| `LocalizationOp.lean` | Sec 4.1 | Definition 4.1 (`locOpLInf`, `locOpL1`), Proposition 4.2 (`pro01`, `prop4_1_locOpLInf`), trace-class estimate `locOpL1_gauge_traceClass_le` |
| `LocalizationOpMp.lean` | Sec 4.1 | `locOp` on $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$, Propositions 4.3–4.4 (`pro1`/`pro2`, `prop4_2_locOp_M1`, `prop4_3_locOp_MInf`), adjoint formula (`locOp_adjoint`, `locOp_isSelfAdjoint`), trace-class membership on $M^1$ |
| `LocalizationOpInterp.lean` | Sec 4.1 | Hadamard three-lines interpolation (`locOp_hadamard_interp_le`), Theorem 4.5 (`th1`, `thm4_4_locOp`), Theorem 4.6 (`th2`, `thm4_5_isCompactOperator`) |
| `SchattenClass.lean` | Sec 4.2 | Positivity for nonnegative symbols, Proposition 4.7 (`pro3`, `prop4_6_locOp_traceClass`), sharp $M^p$-symbol Schatten bound (`locOp_schatten_Mp`), Theorem 4.8 (`thm4_8_locOp_schatten_finite`, `thm4_8_locOp_schatten_top`, `thm4_8_locOp_schatten`) |
| `BerezinSymbol.lean` | Sec 4.2 | Berezin symbol `berezinSymbol`, Theorem 4.9 (`th4`, verbatim $L^1$ lower bound `thm4_9_schatten_twoSided` and strengthened $M^1$ lower bound `thm4_8_schatten_twoSided`), unit-$\ell^2$ sharpness witness for the strengthened $M^1$ bound (`berezinSymbol_unit_ell2_counterexample`), joint non-vacuity (`schattenClass_nonvacuity`) |
| `ModulationBoundedness.lean` | Sec 4.3 | Proposition 4.10 (`pro4`, `locOpModGeneral`, `prop4_9_locOpMod`), kernel `locOpKernel` (`eq53`), Proposition 4.11 (`pro5`, `locOpKernelOp`, `prop4_10_locOpMod_schur`), Remark 4.12 (`locOpMod_eq_locOpKernelOp`), auxiliary $M^p$-symbol/$M^1$-window bound (`locOpMod`, `thm4_12_locOpMod`) |
| `ModulationBoundednessL1.lean` | Sec 4.3 | Embedding `ell2ToModSpace`, $L^1$-symbol localization operator `locOpModL1`, Theorem 4.13 (`th3`, `thm4_13_locOpModL1`), duality pairing (`locOpModL1_pairing`), compatibility (`locOpModL1_eq_locOpL1`, `locOpModL1_of_modPhase_eq_locOpModGeneral`), non-vacuity (`thm4_13_locOpModL1_nonvacuity`) |
| `ModulationCompactness.lean` | Sec 4.4 | Proposition 4.14 (`prop4_13_locOpMod_compact`), Theorem 4.15 (`thm4_14_locOpMod_compact`) |
| `LandauPollakSlepian.lean` | Sec 5 | Balls `ballZn`/`ballTn`, projections `freqProj`/`timeProj`, Proposition 5.1 (`prop5_1_projections`), disproof of Theorem 5.2 (`thm5_2_counterexample`, `thm5_2_counterexample_nonvacuous`), exact shifted-average formula (`locOp_lps_shifted_average_formula`), $0 \le T < 1/2$ case (`locOp_lps_eq_of_T_lt_half`) |
| `Applications.lean` | Sec 6.1–6.3 | Subsection 6.1 paracommutators (`paracommutatorKernel`, `sec6_paracommutator_eq`), Subsection 6.2 paraproducts (`gTilde`, `paraproduct`, `sec7_paraproduct_eq_integral_stft`, `sec7_locOp_apply_conv`, `sec7_locOp_paraproduct`, `sec7_paraproduct_sum`, `sec7_paraproduct_l1_le`), Subsection 6.3 Fourier multipliers (`fourierMultOp`, `fourierMultSymbol`, `sec8_locOp_fourierMultiplier`) |

## Main Source-to-Lean Correspondence

| Paper Result (`main.tex`, compiled LaTeX numbering) | Lean Declaration (`Papers.arxiv_2202_10791.*`) | Status |
|:--- |:--- |:--- |
| STFT convolution (`main.tex:171-172`) | `stftFun_eq_discreteConv`, `stftFun_eq_discreteConv_tilde` | Verified |
| Prop. 2.1 (`eq18`, `eq17`, `main.tex:174-190`) | `prop2_1_orthogonality`, `prop2_1_plancherel`, `prop2_1_inversion` | Verified |
| Def. 3.1 & window independence (`main.tex:218-227`) | `ModSpace`, `modSpaceNorm_equiv` | Verified |
| Sec 3 $M^p$ vs $\ell^p$ remark (`main.tex:227`) | `ModSpace.toEllP`, `modSpace_eq_ellP_discrepancy` | Clarified (see `## Formalization Notes` #1) |
| Sec 3 special windows $\mathcal{S}_{\mathcal{C}} \subseteq \mathcal{S}$, density in $M^1$ (`main.tex:227-232`) | `SchwartzCompactCoeff`, `schwartzCompactCoeff_subset_schwartz`, `schwartzCompactCoeff_dense_M1` | Verified |
| Sec 3 $M^1$ minimality & shift invariance (`main.tex:233`) | `ModSpace.embed_into_shiftInvariant_banach`, `ModSpace.transOp_modOp_general_window` | Verified |
| Sec 3 inclusions $\mathcal{S} \subset M^1 \subset M^2 = \ell^2 \subset M^\infty \subset \mathcal{S}'$ (`main.tex:234-235`) | `SchwartzSeq.toModSpace`, `ModSpace.mono`, `ModSpace.m2EquivEll2`, `ModSpace.toSchwartzDual`, `modSpace_strict_inclusions` | Verified |
| Sec 3 $M^p \hookrightarrow \ell^p$ ($1 \le p \le 2$), $\ell^p \hookrightarrow M^p$ ($2 \le p \le \infty$) & duality $(M^p)' = M^{p'}$ (`main.tex:236`) | `ModSpace.toEllPOfLeTwo`, `ModSpace.ofEllPOfTwoLe`, `ModSpace.toDualEquiv` | Verified |
| Prop. 3.2 (`pro6`, `eq01`, `main.tex:237-242`) | `prop3_1_young`, `prop3_1_young_norm` | Verified |
| Def. 4.1 (`eq41`, `eq42`, `main.tex:276-285`) | `locOpLInf`, `locOpL1`, `locOp` | Verified |
| Prop. 4.2 (`pro01`, `main.tex:304-307`) | `prop4_1_locOpLInf` | Verified |
| Prop. 4.3 (`pro1`, `main.tex:327-330`) | `prop4_2_locOp_M1` | Verified |
| Prop. 4.4 (`pro2`, `main.tex:350-353`) | `prop4_3_locOp_MInf` | Verified |
| Thm. 4.5 (`th1`, `main.tex:370-373`) | `thm4_4_locOp` | Verified |
| Thm. 4.6 (`th2`, `main.tex:389-391`) | `thm4_5_isCompactOperator` | Verified |
| Adjoint formula (`main.tex:407-420`) | `locOp_adjoint`, `locOp_isSelfAdjoint` | Verified |
| Prop. 4.7 (`pro3`, `main.tex:426-429`) | `prop4_6_locOp_traceClass`, `locOp_gauge_traceClass_toReal_le` | Verified |
| Thm. 4.8 (unlabelled, `main.tex:458-461`) | `thm4_8_locOp_schatten`, `thm4_8_locOp_schatten_finite`, `thm4_8_locOp_schatten_top`, `locOp_schatten_Mp` | Verified |
| Thm. 4.9 (`th4`, `main.tex:468-475`) | `thm4_9_schatten_twoSided`, `thm4_8_schatten_twoSided`, `berezinSymbol_unit_ell2_counterexample` | Verified |
| Prop. 4.10 (`pro4`, `main.tex:515-518`) | `prop4_9_locOpMod` | Verified |
| Prop. 4.11 & Remark 4.12 (`pro5`, `eq53`, `main.tex:536-567`) | `prop4_10_locOpMod_schur`, `locOpMod_eq_locOpKernelOp` | Verified |
| Thm. 4.13 (`th3`, `main.tex:569-572`) | `locOpModL1`, `thm4_13_locOpModL1`, `locOpModL1_pairing`, `thm4_13_locOpModL1_nonvacuity` | Verified |
| Prop. 4.14 (unlabelled, `main.tex:590-592`) | `prop4_13_locOpMod_compact` | Verified |
| Thm. 4.15 (unlabelled, `main.tex:621-623`) | `thm4_14_locOpMod_compact` | Verified |
| Prop. 5.1 (`main.tex:647-649`) | `prop5_1_projections` | Verified |
| Thm. 5.2 (`main.tex:695-718`) | `thm5_2_counterexample`, `thm5_2_counterexample_nonvacuous`, `locOp_lps_shifted_average_formula` | Refuted (see `## Formalization Notes` #2) |
| Sec 6.1 Paracommutators (`sec6`, `eq21`, `main.tex:766-790`) | `sec6_paracommutator_eq` | Verified |
| Sec 6.2 Paraproducts (`sec7`, `main.tex:792-845`) | `sec7_locOp_apply_conv`, `sec7_locOp_paraproduct`, `sec7_paraproduct_sum`, `sec7_paraproduct_l1_le` | Verified |
| Sec 6.3 Fourier Multipliers (`sec8`, `main.tex:847-878`) | `sec8_locOp_fourierMultiplier` | Verified |
