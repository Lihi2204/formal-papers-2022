# Improved Resource-Tunable Near-Term Quantum Algorithms for Transition Probabilities (`arXiv:2206.14213`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, lemmas, algorithmic correctness
theorems, resource-scaling identities, and non-Hermitian block-dilation extension in:

> Nicolas PD Sawaya and Joonsuk Huh, *"Improved resource-tunable near-term quantum algorithms for
> transition probabilities, with applications in physics and variational quantum linear algebra"*,
> `arXiv:2206.14213`, DOI `10.1002/qute.202300042`.

All formalizable mathematical claims of Sections 2, 3, and Appendix A of `arXiv:2206.14213` are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero custom axioms, and zero megatheorem axioms. Section 4 of the source paper
reports numerical simulations (SciPy, mat2qubit, OpenFermion) and empirical plots, which lie outside
the deductive theorem-proving scope; the analytical definitions and exact spectral norms of the toy
benchmark operators $A_{\text{loc}}$ and $A_{\text{nonloc}}$ introduced in Section 2 are formally
proved.

## Source & Attribution

- **Title**: *Improved resource-tunable near-term quantum algorithms for transition probabilities, with applications in physics and variational quantum linear algebra*
- **Author(s)**: Nicolas PD Sawaya, Joonsuk Huh
- **Copyright**: Copyright © 2022 Nicolas PD Sawaya, Joonsuk Huh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14213 (`arXiv:2206.14213v3`); DOI: https://doi.org/10.1002/qute.202300042
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Upstream Reuse

Every declaration lives inside `namespace Papers.arxiv_2206_14213` and is exported through the
root module `Papers.arxiv_2206_14213` (`Papers/arxiv_2206_14213.lean`):

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2206_14213.Defs` | Sec. 2 (Eqs. 1–2), Sec. 3.1 (Lemmas 1–2) | `transAmp`, `transProb`, `pauliLinearComb`, `pauliY`, `acuteState`, `graveState`, `dotOp`, Lemmas 1–2 |
| `Papers.arxiv_2206_14213.NotrapSD` | Sec. 2.1 (Eqs. 5–6), Sec. 3.1 (Eq. 19) | `ibeW1`–`ibeW4`, Ibe reconstruction, NOTraP-SD exactness, circuit count `N_W`, counterexamples & witness |
| `Papers.arxiv_2206_14213.ExpSeries` | Sec. 3.2–3.4 shared analytical core | Unitarity of `exp (∓ i τ A)`, 1st-order Suzuki–Trotter Cauchy series, even series, `PaperLib` Richardson bridge |
| `Papers.arxiv_2206_14213.NotrapHD` | Sec. 3.2–3.3 (Eqs. 20–24) | Exact & Trotterized NOTraP-HD expansions, `2 × 2` Richardson inverse `V = T⁻¹`, optimal `τ₀ = τ₁ / √2`, variance propagation |
| `Papers.arxiv_2206_14213.NotrapT` | Sec. 3.4 (Eq. 26) | Grouping partition, `S±^(u)` / `S±^(uv)`, `N_G = 2` & general `N_G` NOTraP-T, arbitrary-`n_τ` extrapolation, circuit count |
| `Papers.arxiv_2206_14213.ResourcesAndNonHermitian` | Sec. 2 (Eqs. 3–4, 7–15), Appendix A (Eqs. 27–30) | `A_loc`, `A_nonloc` exact norms, Ibe/VQLS depth & shot scaling, non-Hermitian Hermitian dilation |

### Upstream Declarations Reused

- **`CslibFrontier`**: `Cslib.Quantum.ket`, `Cslib.Quantum.norm_ket`, `Cslib.Quantum.prodState`,
  `Cslib.Quantum.norm_prodState`, `Cslib.Quantum.inner_prodState`, `Cslib.Quantum.pauliX`,
  `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliXPow` (`CslibFrontier.Foundations.Quantum.{Pauli,
  Measurement, Bipartite, PauliTwirl}`).
- **`PaperLib`**: `NumericalAnalysis.richardsonCombine`, `NumericalAnalysis.dyadicRichardson`,
  `NumericalAnalysis.dyadicRichardson_two`, `NumericalAnalysis.richardsonCombine_isBigO_nhdsGT`
  (`PaperLib.NumericalAnalysis.RichardsonExtrapolation`).
- **`TauCeti`**: `LinearMap.hermitianDilation`
  (`TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic`), `TauCeti.pauli`
  (`TauCeti.LinearAlgebra.Matrix.Pauli`), `Matrix.l2OpNormedAlgebraReal`
  (`TauCeti.Analysis.Matrix.L2OpNorm`), `TauCeti.normedAlgebraRatOfReal`
  (`TauCeti.Analysis.Normed.Algebra.Basic`).
- **`Mathlib`**: `EuclideanSpace`, `Matrix.toEuclideanCLM`, `Matrix.Norms.L2Operator`,
  `NormedSpace.exp`, `Asymptotics.IsBigO`, `ProbabilityTheory.variance`,
  `ProbabilityTheory.variance_sum_pi`, `ProbabilityTheory.variance_le_sq_of_bounded`.

## Source-to-Lean Map

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2206_14213.*`) |
| :--- | :--- |
| Eq. (1)–(2) (`main.tex:157-166`) | `transAmp`, `transProb`, `pauliLinearComb`, `pauliLinearComb_isHermitian` |
| Eqs. (3)–(4) (`main.tex:171-183`) | `opAloc`, `opAnonloc`, `allPauliX_mul_singlePauliX`, `norm_opAloc`, `norm_opAnonloc` |
| Eq. `\eqref{eq:w1234}` (`main.tex:205-213`) | `ibeW1`–`ibeW4`, `ibeU2_mem_unitaryGroup`, `ibeU3_mem_unitaryGroup`, `ibeW_mem_Icc_of_unit` |
| Eq. `\eqref{eq:aAb_sq_1}` (`main.tex:219-224`) | `ibeRecon`, `ibeRecon_eq_transProb_of_orthogonal` |
| Eq. `\eqref{eq:aAb_sq_2}` (`main.tex:228-234`) | `ibeReconRearranged`, `ibeReconRearranged_eq_transProb_of_orthogonal`, `ibeReconLiteralEq6_counterexample` |
| Depth & shot scaling (`main.tex:242-326`) | `ibeMaxDepth_eq`, `vqlsMaxDepth_eq`, `equalUncertaintyError_le`, `notrapSDCircuitCount_real`, `notrapSDShotCount_ones`, `vqls_transProb_eq`, `vqlsShotCount_ones` |
| Lemma 1 `\label{lem:1}` (`main.tex:353-365`) | `inner_acuteState_graveState` |
| Lemma 2 `\label{lem:2}` (`main.tex:368-381`) | `transAmp_dotOp`, `transProb_dotOp` |
| NOTraP-SD (`main.tex:382-386`) | `notrapSDRecon_eq_transProb`, `notrapSDReconRearranged_eq_transProb`, `ibeRecon_nonorthogonal_counterexample`, `notrapSD_nonvacuity_witness` |
| Eq. `\eqref{eq:f_expan}` (`main.tex:401-407`) | `notrapHDFunc`, `hasSum_notrapHDFunc`, `notrapHDCoeff_one`, `notrapHDCoeff_two`, `notrapHDFunc_asymptotics_eight`, `unorthogonalized_exp_asymptotics` |
| Trotter NOTraP-HD (`main.tex:414-423`) | `trotterFirstOrder`, `trotterFirstOrder_sub_exp_isBigO`, `notrapHDApproxFunc_trotter_asymptotics_six`, `notrapHDApproxFunc_general_asymptotics_six` |
| Richardson `T, V, Q'` (`main.tex:438-483`) | `richardsonT`, `richardsonV`, `richardsonT_mul_richardsonV`, `notrapHDEstimator_eq_four_circuits`, `notrapHD_extrapError_eq`, `notrapHD_extrapError_isBigO` |
| Optimal `τ₀ = τ₁ / √2` & `PaperLib` bridge (`main.tex:501`) | `richardsonV_sign_and_dominance`, `richardsonV_zero_zero_ge_min`, `richardsonV_zero_zero_eq_min_iff`, `notrapHDEstimator_eq_dyadicRichardson_two`, `notrapHD_richardsonCombine_isBigO`, `trotter_richardsonCombine_isBigO` |
| Eq. `\eqref{eq:Qmeasuncert}` (`main.tex:487-499`) | `variance_le_quarter_of_mem_Icc`, `sampleMean_variance_eq`, `notrapHD_variance_estimator` |
| Eq. `\eqref{eq:interp_decomp}` (`main.tex:520-525`) | `groupedOp`, `pairwiseDisjoint_of_biUnion_eq_univ_of_sum_card`, `pauliLinearComb_eq_sum_groups` |
| NOTraP-T observables & `N_G = 2` (`main.tex:529-571`) | `notrapTSPlus`, `notrapTSMinus`, `notrapTSPairMinus`, `notrapTSPairPlus`, `notrapTS_single_asymptotics`, `notrapTS_pair_asymptotics`, `notrapTS_trotterized_pair_asymptotics`, `notrapT_two_groups_asymptotics`, `notrapT_two_groups_not_bigO_pow_four` |
| Eq. `\eqref{eq:aAb_interp}` & circuits (`main.tex:576-600`) | `notrapTEstimator_asymptotics`, `notrapTEstimatorUnsimplified_asymptotics`, `notrapT_richardsonCombine_isBigO`, `notrapTCircuitCount_eq`, `notrapT_nonvacuity_witness` |
| Appendix A (`main.tex:761-790`) | `hermPart`, `antiHermPart`, `blockDilation`, `blockDilation_isHermitian`, `transAmp_blockDilation`, `blockDilation_eq_tauCeti_hermitianDilation`, `blockDilation_eq_pauli_pos`, `appendixA_literal_eq29_counterexample` |

## Formalization Notes

During formalization of `arXiv:2206.14213`, five localized algebraic or sign slips in intermediate
displays of `main.tex` were identified, verified via compiling
counterexamples under standard Lean axioms, and repaired so that every main algorithm and scaling
conclusion holds rigorously:

1. **Diagonal $W_1^{(k)}$ coefficient in rearranged Ibe formula (`main.tex:231`, Eq. `\eqref{eq:aAb_sq_2}`):**
   Collecting the $-g_k g_l (W_1^{(k)} + W_1^{(l)})$ terms from Eq. `\eqref{eq:aAb_sq_1}`
   (`main.tex:221-223`) yields the coefficient $g_k^2 - \sum_{l \neq k} g_k g_l = 2 g_k^2 -
   \sum_l g_k g_l$ on $W_1^{(k)}$, whereas `main.tex:231` prints $g_k^2 - 2\sum_{l < k} g_k g_l$
   (which double-counts $l < k$ and omits $l > k$). On orthogonal unit states $|0\rangle, |1\rangle$
   with $A = X + Z$, `Papers.arxiv_2206_14213.ibeReconLiteralEq6_counterexample` proves that the
   printed expression evaluates to $2 \neq 1 = |\langle 0 | X + Z | 1 \rangle|^2$. The repaired
   identity is proved in `Papers.arxiv_2206_14213.ibeReconRearranged_eq_transProb_of_orthogonal`
   and `Papers.arxiv_2206_14213.notrapSDReconRearranged_eq_transProb`.

2. **Shot-count derivative sum and relative-error exponent (`main.tex:291, 298, 304`, Eq. `\eqref{eq:ntot_general}`):**
   - In `main.tex:291`, the inner sum inside $(2 g_k^2 - \sum_{l < k} g_k g_l)^2$ is restricted to
     $l < k$ rather than running over all $l$, producing $\frac{1}{6} N_P (2 N_P^2 - 15 N_P + 37)$
     at $g_k = 1$ (`main.tex:298`) instead of the exact value $N_P (N_P - 2)^2$ from the repaired
     Eq. `\eqref{eq:aAb_sq_2}` (both retain the stated $\Theta(N_P^5 / \varepsilon_Q^2)$ scaling).
     `Papers.arxiv_2206_14213.notrapSDShotCountLiteralEq11_counterexample` exhibits the
     discrepancy ($70 \neq 45$ at $N_P = 2, g_k = 1, \varepsilon_Q = 1$), and both closed-form
     polynomials are proved in `Papers.arxiv_2206_14213.notrapSDShotCount_ones` and
     `Papers.arxiv_2206_14213.notrapSDShotCountLiteralEq11_ones`.
   - At `main.tex:304`, substituting $\varepsilon_Q = \eta_Q \|A\|^2$ into
     $n_{\text{tot}} \propto 1 / \varepsilon_Q^2$ divides by $\|A\|^4$ (not $\|A\|^2$); together
     with the exact spectral norms $\|A_{\text{loc}}\| = \|A_{\text{nonloc}}\| = \sqrt{n_q}$ (or
     $n_q$ without the $1/\sqrt{n_q}$ factor of Eqs. 3–4), the shot count is scale-invariant under
     $A \mapsto c A, \varepsilon_Q \mapsto c^2 \varepsilon_Q$ and equals
     $(3 n_q - 1)(2 n_q^2 + n_q - 1) / (4 n_q^2 \eta_Q^2) = \Theta(n_q / \eta_Q^2)$ rather than
     $\mathcal{O}(n_q^3 / \eta_Q^2)$. These are proved in
     `Papers.arxiv_2206_14213.notrapSDShotCount_scale_invariant`,
     `Papers.arxiv_2206_14213.notrapSDShotCount_relError_aloc`, `norm_opAloc`, and
     `norm_opAnonloc`.

3. **VQLS off-diagonal derivative factor (`main.tex:315`):**
   In the VQLS expansion `main.tex:311`, each cross-term observable has coefficient $2 g_k g_l$, so
   its squared partial derivative is $4 g_k^2 g_l^2$, whereas `main.tex:315` writes $2 g_k^2 g_l^2$
   (preserving the $\Theta(N_P^4 / \varepsilon_Q^2)$ scaling).
   `Papers.arxiv_2206_14213.vqlsShotCountLiteralEq14_counterexample` verifies the factor difference
   ($12 \neq 18$ at $N_P = 2, g_k = 1$), and the exact formula is proved in
   `Papers.arxiv_2206_14213.vqlsShotCount_ones`.

4. **NOTraP-T $N_G = 2$ remainder order (`main.tex:571`):**
   Dividing $S_+^{(uv)} + S_-^{(uv)} = 2\tau^2 |\langle a | A | b \rangle|^2 + \mathcal{O}(\tau^4)$
   by $2\tau^2$ gives remainder $\mathcal{O}(\tau^4)/\tau^2 = \mathcal{O}(\tau^2)$ (as written in
   the general-$N_G$ displays `main.tex:579, 590`), whereas `main.tex:571` omits dividing the
   remainder by $\tau^2$ and writes $\mathcal{O}(\tau^4)$. For $G_0 = G_1 = \frac{1}{2} I$ and
   $|a\rangle = |b\rangle = |0\rangle$,
   `Papers.arxiv_2206_14213.notrapT_two_groups_not_bigO_pow_four` proves that the remainder has
   exact leading term $-\frac{1}{3}\tau^2$ and is not $\mathcal{O}(\tau^4)$, while
   `Papers.arxiv_2206_14213.notrapT_two_groups_asymptotics` proves the sharp $\mathcal{O}(\tau^2)$
   bound.

5. **Sign in Appendix A Pauli block-dilation identity (`main.tex:779`, Appendix A):**
   With the standard Pauli matrix $Y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$, the Hermitian
   dilation $\begin{pmatrix} 0 & A \\ A^\dagger & 0 \end{pmatrix}$ of `main.tex:765-768` equals
   $X \otimes A_H + Y \otimes (i A_{AH})$, whereas the expression $X \otimes A_H + Y \otimes (-i)
   A_{AH}$ printed in `main.tex:779` equals $\begin{pmatrix} 0 & A^\dagger \\ A & 0 \end{pmatrix}$.
   `Papers.arxiv_2206_14213.appendixA_literal_eq29_counterexample` refutes the printed sign on a
   concrete non-Hermitian $2 \times 2$ matrix, `Papers.arxiv_2206_14213.blockDilation_eq_pauli_pos`
   proves the repaired identity, `Papers.arxiv_2206_14213.pauli_neg_I_eq_blockDilation_conjTranspose`
   characterizes the printed expression, and
   `Papers.arxiv_2206_14213.blockDilation_eq_tauCeti_hermitianDilation` bridges the dilation to
   `TauCeti`'s `LinearMap.hermitianDilation`.
