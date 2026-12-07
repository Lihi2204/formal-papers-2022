# Hidden Bethe States in a Partially Integrable Model (`arXiv:2205.03425v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Zhao Zhang and Giuseppe Mussardo, *"Hidden Bethe states in a partially integrable model"* (`arXiv:2205.03425v3`, *Phys. Rev. B* **106**, 134420), placed entirely inside `namespace Papers.arxiv_2205_03425`.

## Source & Attribution

- **Title**: *Hidden Bethe states in a partially integrable model*
- **Author(s)**: Zhao Zhang, Giuseppe Mussardo
- **Copyright**: Copyright © 2022 Zhao Zhang, Giuseppe Mussardo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03425 (`arXiv:2205.03425v3`); DOI: https://doi.org/10.1103/PhysRevB.106.134420; arXiv cond-mat.stat-mech (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers all mathematical constructions, figures (`basis.jpg`, `Youngtb.jpg`, `YBE.jpg`), equations, and proofs across Sections II–V and Appendices A–D of `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`).
- **Non-theorem source prose**: Section I (Introduction) and Section VI (Conclusions and Outlooks) are prose background and physical discussion (such as cold-atom realizations and Sommerfeld diffraction) containing no formal mathematical theorems. Passing literature remarks in Section IV (Lieb–Mattis / Hakobyan ordering, lines 396–397) and Section III.C (Yang–Yang XXZ energy density citation, line 371) are historical context; the model's exact frustration-free ground state (`GroundState.lean`) and scar eigenvalue energy-density bounds (`ManyBodyScars.lean`) are proved directly under standard Lean axioms.

## Module Map

Root umbrella module: [`Papers/arxiv_2205_03425.lean`](Papers/arxiv_2205_03425/). All 20 leaf modules live under `Papers/arxiv_2205_03425/`:

| Module | Source Location | Main Content & Key Declarations |
| :--- | :--- | :--- |
| `Model.lean` | Sec. II (`\eqref{eq:ham}`, lines 96–122) | Periodic spin-chain Hilbert space `SpinChainSpace`, `hamiltonian`, Hermiticity, `colorPermOp` ($\mathfrak{S}_N$), `unitaryTensorOp` ($U(N)$/$SU(N)$ at $\Delta = 0$ and breaking for $\Delta \ne 0$), `translationOp`. |
| `Sectors.lean` | Sec. II (`\eqref{eq:hamsec}`, lines 113–122) | `ParticleContent`, orthogonal Krylov `sectorSubmodule` decomposition, `speciesStabilizer`, restricted Hamiltonian `hamiltonian_sector_eq`. |
| `GroundState.lean` | Fig. 2, Sec. III.A, Sec. V.A | Young diagram shapes (`genericRowPartition`, `rectangularPartition`, `twoRowPartition`, `scarredHookPartition`), frustration-free `slaterGroundState`, variational lower bound `re_inner_hamiltonian_ge`. |
| `AntisymmetricBasis.lean` | Sec. III.A (`\eqref{eq:basis}`, `\eqref{eq:eigstate}`), Fig. 1 | `SiteConfig`, `scarBasisKet`, `fig1Config12`, `fig1Config35`, orthonormality, $\binom{L}{n}$-dimensional `scarSubspace`, `scarState` norm. |
| `ScarBasisActions.lean` | Sec. III.A (`\eqref{eq:P}`, `\eqref{eq:apbc}`) | Bond actions `transpositionOp_scarBasisKet` and `anisotropyOp_scarBasisKet_*`, wrap-around sign $(-1)^n$, invariance `hamiltonian_mapsTo_scarSubspace`. |
| `DiscreteHelmholtz.lean` | Sec. III.A (`\eqref{eq:eig}`–`\eqref{eq:adjdelt}`) | `translateSiteConfig`, `translationOp_scarBasisKet`, `scarLaplacian`, Helmholtz equivalence `hamiltonian_scarState_eq_smul_iff`, non-adjacent & contiguous-string reductions. |
| `TwoBody.lean` | Sec. III.B.1–3 (lines 191–269) | Two-body recurrence, double-root APBC impossibility, isotropic Bethe eigenstates, $1/L^2$ spectral gap scaling. |
| `TwoBodyAnisotropic.lean` | Sec. III.B.4 (lines 270–291) | General $\Delta \in \mathbb{R}$ two-body Bethe Ansatz, logarithmic BAE (`IntermediateValue`), exact squared norm, $L = 4$ witnesses. |
| `ManyBodyScars.lean` | Sec. III.C (`\label{sec:mb}`, lines 292–375) | General-$n$ Bethe Ansatz eigenstate theorem, cyclic product & log BAE, total momentum, $\Delta = 0$ spanning basis, sector ground-state energies, $1/\pi$ thermodynamic gap limit, energy-density bounds. |
| `MultiSpeciesBasis.lean` | Sec. IV (`\eqref{eq:multieig}`–`\eqref{eq:multiwf}`), App. C | Lexicographic `siteColorLt`, `multiSpeciesKet`, `IsSectorAntisymmetric`, nearest-neighbor `transpositionOp` & `anisotropyOp` bond formulas. |
| `YangOperators.lean` | Sec. IV (`\eqref{eq:Ydef}`), App. C (lines 625–680) | Difference equations `NonAdjacentDiffEq`/`AdjacentDiffEq`, `leftRegRep`, `yangYOp`, `yangSOp`, `yangMatchingEq_iff`, `betheSectorWave`, `isSectorAntisymmetric_betheSectorWave`, `betheSectorWave_adj_boundary_of_rightMatching`, `betheSectorWave_boundary_of_matching`, `betheSectorWave_boundary_of_matching_one`, `betheSectorWave_adj_boundary_of_yangYOp`, `betheSectorWave_adj_boundary_of_rightYang`, `betheSectorWave_boundary_of_yangYOp`, `betheSectorWave_boundary_of_yangYOp_one`. |
| `YangBaxterPoly.lean` | Sec. IV (`\eqref{eq:YBE}`, lines 443–466) | Standalone polynomial factorizations `ybe1_poly_factor`, `ybe2_poly_factor` and unreduced residuals `unreducedMixedYBE1`, `unreducedMixedYBE2`, `unreducedMixedYBE_factors`, `unreducedMixedYBE_forall_delta_iff`. |
| `YangBaxter.lean` | Sec. IV (`\eqref{eq:reflcoeff}`–`\eqref{eq:YBE}`), Fig. 3 | `isotropicRapidity`, `sameColorPhase`, unitarity, pure YBE, `RegularMixedDenoms`, mixed-color YBE breakdown & regular exceptional momentum loci (re-exporting `YangBaxterPoly`). |
| `OrbachNorm.lean` | App. A (`\eqref{eq:paravp}`–`\eqref{eq:paramu}`), App. B | Three-regime Orbach parameterization `orbachEta`/`orbachPhi`/`orbachMu`, general root-of-unity orthogonality/norm $L^n$, $n = L$ Slater determinant check. |
| `NestedBetheAnsatz.lean` | App. D (`\label{App:nestedBA}`, lines 681–713) | Coordinate-sector PBC, `isoRepSOp`, `conjRepSOp`, `monodromyPaper`/`monodromyTransfer`/`isoMonodromyForward`, `liebWuMomentum`, `rapidity_liebWuMomentum`, `IsLiebWuSolution`, `IsRectLogLiebWuSolution`, `exists_liebWuSolution_rect_three_one`, `Fin 3 → ℂ` one-magnon ABA. |
| `SlaterEntropy.lean` | Sec. V.A (lines 472–490) | `bipartiteReducedDensity`, `vonNeumannEntropy_blockDiagonal'`, `normSlaterGroundState_schmidt`, `vonNeumannEntropy_slaterGroundState`, Stirling volume-law limit $S_A / (2l) \to \log 2$. |
| `SiteBipartition.lean` | Sec. V.B (lines 494–501) | `validLeftCountSet`, `siteConfigSplitEquiv`, `bgSiteEquiv`, `complSiteIso_joinSiteConfig`, `scarSign_joinSiteConfig`. |
| `ScarBipartition.lean` | Sec. V.B (lines 496–501) | `bgSplitPerm`, `leftScarKet`, `rightScarKet`, mutual orthonormality, `scarBasisKet_joinSiteConfig`. |
| `EntanglementEntropy.lean` | Sec. V.B (lines 492–523) | `normScarState_schmidt`, `bipartiteReducedDensity_normScarState`, `vonNeumannEntropy_normScarState_eq`, upper/lower bounds, Stirling asymptotic estimate, `freeBetheState_entanglement_bounds`. |
| `Errata.lean` | Sec. III.A, III.C, IV, App. C, App. D | `standingAssumptions_nonvacuous`, `isotropicRapidity_liebWuMomentum`, sector/Yang non-vacuity witnesses (`isSectorAntisymmetric_betheSectorWave_witness`, `betheSectorWave_boundary_matching_witness`, `yangMatchingEq_witness`), and explicit disproof witnesses for all five repaired statement discrepancies (`appC_leftReg_matching_ne_twoBodyBoundaryCond`, etc.). |

## Formalization Notes

Five minor mathematical discrepancies in `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`) were identified during formalization. Each is accompanied by a compiling counterexample under all standing and local paper hypotheses in `Papers/arxiv_2205_03425/Errata.lean` (with joint non-vacuity of the standing hypotheses verified by `Papers.arxiv_2205_03425.standingAssumptions_nonvacuous`) and formalized in repaired form in the main modules:

1. **Anti-periodic boundary sign in `\eqref{eq:apbc}` and even-$L$ translation signs** (`AFMXXZPRB2nd.tex:155-157`, `AFMXXZPRB2nd.tex:211`, `arXiv:2205.03425v3`):
   - Under `\eqref{eq:basis}` and `\eqref{eq:P}`, wrapping a particle across bond $(L, 1)$ multiplies by $(-1)^n$ (`transpositionOp_scarBasisKet_wrapRight` in `ScarBasisActions.lean`), so matching $P_{L,1}|i_1,\dots,i_{n-1},L\rangle = -|i_1,\dots,i_{n-1},L+1\rangle$ requires $|i_1,\dots,i_{n-1},L+1\rangle \equiv (-1)^{n-1}|1,i_1,\dots,i_{n-1}\rangle$ (consistent with the weight boundary condition on line 180) rather than $(-1)^L$ in `\eqref{eq:apbc}`. For $n = 2$ and even $L$, line 211 also writes $T^2|L-1, L\rangle = -T|1, L\rangle = |1, 2\rangle$, whereas `translationOp_scarBasisKet` (`DiscreteHelmholtz.lean`) gives $T|L-1, L\rangle = +|1, L\rangle$ and $T|1, L\rangle = +|1, 2\rangle$.
   - Counterexamples: `Papers.arxiv_2205_03425.apbc_eq_refuted_of_even`, `Papers.arxiv_2205_03425.apbc_eq_refuted`, and `Papers.arxiv_2205_03425.translation_scarBasisKet_even_L_refuted` (`Errata.lean`).
   - Repairs: `transpositionOp_scarBasisKet_wrapRight` (`ScarBasisActions.lean`), `translationOp_scarBasisKet` (`DiscreteHelmholtz.lean`), `translationOp_scarState_twoBody` / `translationOp_scarState_twoBodySepWeight` (`TwoBody.lean`), and `hamiltonian_scarState_betheScarWeight` (`ManyBodyScars.lean`).

2. **Thermodynamic excitation gap coefficient** (`AFMXXZPRB2nd.tex:364`, `arXiv:2205.03425v3`):
   - Line 364 states $E - E_0 \to 2L\left(\frac{n}{L} - \frac{2}{\pi}\sin\frac{\pi n}{L}\right)$ at $\Delta = 0$, which becomes negative at half filling ($1 - 4/\pi < 0$). From lines 358–363, Lagrange's trigonometric identity yields $E - (-L) = 2\left(n - \frac{\sin(\pi n/L)}{\sin(\pi/L)}\right) \sim 2L\left(\frac{n}{L} - \frac{1}{\pi}\sin\frac{\pi n}{L}\right)$, with coefficient $1/\pi$ instead of $2/\pi$.
   - Counterexamples: `Papers.arxiv_2205_03425.claimed_thermo_gap_negative_at_half`, `Papers.arxiv_2205_03425.actual_thermo_gap_pos_at_half`, and `Papers.arxiv_2205_03425.tendsto_freeSectorGap_ne_claimed_two_div_pi` (`Errata.lean`).
   - Repairs: `freeSectorEnergyEven_eq_lagrange`, `freeSectorEnergyOdd_eq_lagrange`, `tendsto_freeSectorGap_div`, and `thermodynamicGapLimit_ne_paper_two_div_pi` (`ManyBodyScars.lean`).

3. **Mixed-color Yang–Baxter equation: $\Delta \to \infty$ claim, singular branches, and Figure 3 label** (`AFMXXZPRB2nd.tex:443-446`, `AFMXXZPRB2nd.tex:455-466`, Fig. 3 `YBE.jpg`, `arXiv:2205.03425v3`):
   - Line 446 states that `\eqref{eq:YBE}` holds when $\Delta = 0$ or $\Delta \to \infty$, whereas at fixed regular momenta the residuals fail to vanish for all $\Delta \notin \{0, -1\}$ and do not converge to $0$ as $\Delta \to \infty$. On the regular non-singular locus `RegularMixedDenoms`, `\eqref{eq:YBE}` holds across $\Delta \ge 0$ iff one of the first four branches ($\mu_k = 1$, $\mu_j = \mu_i$, $\mu_k = \mu_j$, $\mu_k = \mu_i$, lines 457–460) holds; the remaining three cleared-numerator branches ($\mu_j = 2 - 1/\mu_i$, $\mu_k = 2 - 1/\mu_j$, $\mu_k = 2 - 1/\mu_i$, lines 461–463) force a scattering denominator $\mu_a\mu_b - 2\mu_a + 1$ to vanish. In Figure 3 (`YBE.jpg`, bottom-right), the top-right outgoing crossing reflects the red/blue colors and corresponds to $R_{ij}$ as in `\eqref{eq:YBE}` line 444 rather than the printed label $T_{ij}$.
   - Counterexamples: `Papers.arxiv_2205_03425.mixedYBE_large_delta_refuted` and `Papers.arxiv_2205_03425.unreduced_additional_branches_singular` (`Errata.lean`).
   - Repairs: `mixedYBE2_iff`, `mixedYBE1_and_mixedYBE2_forall_delta_iff`, and `unreducedMixedYBE_forall_delta_iff` (`YangBaxter.lean`).

4. **Appendix D cyclic monodromy ordering, momentum convention, and rectangular $[l^s]$ nesting stage count** (`AFMXXZPRB2nd.tex:691-694`, `AFMXXZPRB2nd.tex:707-712`, `arXiv:2205.03425v3`):
   - With $S'_{ab}(\lambda) = \frac{\lambda_a - \lambda_b + i\pi_{\tilde{R}}(\tau_{ab})}{\lambda_a - \lambda_b + i}$, the product $S'_{(j+1)j}\cdots S'_{nj}S'_{1j}\cdots S'_{(j-1)j}$ (`monodromyPaper`, line 693) is the exact two-sided inverse of the cyclic transfer monodromy $S'_{j(j-1)}\cdots S'_{j1}S'_{jn}\cdots S'_{j(j+1)}$ (`monodromyTransfer`) and matches `isoMonodromyForward` up to $\prod_{k \ne j}\frac{\lambda_j - \lambda_k - i}{\lambda_j - \lambda_k + i}$. The Bethe momentum map `liebWuMomentum` formalizes $+\frac{x + i/2}{x - i/2}$ directly from Sec. IV `\eqref{eq:reflcoeff}` / App. D (exact Cayley inverse of `isotropicRapidity`, verified by `isotropicRapidity_liebWuMomentum` in `Errata.lean`). In lines 707–712, the rectangular diagram $[l^s]$ ($L = sl$) has $s - 1$ auxiliary Bethe families (`Fin (s - 1)`) of ranks $(s-1)l, \dots, l$, ending at $\Lambda^{(s-1)}$ rather than $\Lambda^{(s)}$; `isLiebWuSolution_of_isRectLogLiebWuSolution` holds unconditionally for all positive $s, l$, including odd $sl$ (`exists_liebWuSolution_rect_three_one`).
   - Counterexamples: `Papers.arxiv_2205_03425.monodromyPaper_ne_monodromyTransfer_example` and `Papers.arxiv_2205_03425.rectStageCount_lt_s` (`Errata.lean`).
   - Repairs: `monodromyPaper_mul_monodromyTransfer`, `monodromyTransfer_mul_monodromyPaper`, `isoRepSOp_eq_smul_conjRepSOp_swap`, `isoMonodromyForward_eq_smul_monodromyPaper`, `rectStageRank`, and `isLiebWuSolution_of_isRectLogLiebWuSolution` (`NestedBetheAnsatz.lean`).

5. **Appendix C sector-coordinate indexing, left-vs-right sector action, and exponent typo** (`AFMXXZPRB2nd.tex:625-667`, `arXiv:2205.03425v3`):
   - In `betheSectorWave` (`YangOperators.lean`), matching Sec. IV `\eqref{eq:multiwf}` (`sectorBetheWaveFun`), the plane-wave phase for sector $Q$ uses $\prod_k \mu_{P k}^{q_{Q k}}$ (`(x (Q k)).1`) for all $Q \in \mathfrak{S}_n$. In Appendix C (`AFMXXZPRB2nd.tex:640-667`), the derivation swaps between slot positions $(a, a+1)$ and sector-permuted positions $(Q a, Q(a+1))$, mixes left-sector permutations $\tau_{a(a+1)} Q$ with right-sector transpositions $Q \tau_{a(a+1)}$, and writes $(\mu_i \mu_j)^a$ on line 657 for $(\mu_i \mu_j)^{q_{Qa}}$. Literal left-regular matching `leftRegRep n (Equiv.swap a b)` does not imply `TwoBodyBoundaryCond` at slots `(a, b)` when $Q \ne 1$ does not fix $a, b$ (`Papers.arxiv_2205_03425.appC_leftReg_matching_ne_twoBodyBoundaryCond` in `Errata.lean`); the boundary condition holds generally at slots `(Q a, Q b)` under right-sector matching (`betheSectorWave_adj_boundary_of_rightMatching`, `betheSectorWave_adj_boundary_of_yangYOp`, `betheSectorWave_adj_boundary_of_rightYang`) and at `(a, b)` when $Q a = a$ and $Q b = b$ (`betheSectorWave_boundary_of_matching`, `betheSectorWave_boundary_of_yangYOp`, specialized to $Q = 1$ in `*_one`).
   - Counterexample: `Papers.arxiv_2205_03425.appC_leftReg_matching_ne_twoBodyBoundaryCond` (`Errata.lean`).
   - Repairs: `betheSectorWave`, `isSectorAntisymmetric_betheSectorWave`, `betheSectorWave_adj_boundary_of_rightMatching`, `betheSectorWave_boundary_of_matching`, `betheSectorWave_boundary_of_matching_one`, `betheSectorWave_adj_boundary_of_yangYOp`, `betheSectorWave_adj_boundary_of_rightYang`, `betheSectorWave_boundary_of_yangYOp`, `betheSectorWave_boundary_of_yangYOp_one` (`YangOperators.lean`).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2205_03425'
```
