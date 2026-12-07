# Can Quantum Rabi Model with $A^2$-Term Avoid No-Go Theorem for Spontaneous SUSY Breaking? (`arXiv:2209.04546v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Masao Hirokawa's paper *"Can quantum Rabi model with $A^2$-term avoid no-go theorem for spontaneous SUSY breaking?"* (`arXiv:2209.04546v3`).

## Source & Attribution

- **Title**: *Can quantum Rabi model with A^2-term avoid no-go theorem for spontaneous SUSY breaking?*
- **Author(s)**: Masao Hirokawa
- **Copyright**: Copyright © 2022 Masao Hirokawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04546 (`arXiv:2209.04546v3`); arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, operator transformations, norm-resolvent limits, and spectral/supersymmetric claims from `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v3`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantum Rabi Hamiltonian with $A^2$-Term (`eq:hamiltonian_0`)**:
   - Defined as the closure `rabiHamiltonian hbar ω_a ω_c g C` of the essentially self-adjoint core `rabiCoreH` on `𝓢(ℝ, ℂ) ⊕ 𝓢(ℝ, ℂ)` inside `WithLp 2 (L²(ℝ) × L²(ℝ))` (`RabiHilbert`).
   - Proved self-adjoint, bounded below, and having compact resolvent (`isSelfAdjoint_rabiHamiltonian`, `hasLowerBound_rabiHamiltonian`, `hasCompactResolvent_rabiHamiltonian`).
   - Proved the Hopfield–Bogoliubov unitary transformation (`eq:hb-trans`, `rabiHamiltonian_hb_trans`) and the spin-displacement unitary transformation (`eq:ut`, `rabiHamiltonian_C_zero_eq_ut`), as well as the effective Bose field mass identity `m[r]² / (2 ħ²) φ² = ħ C r² g₀² (a + a†)²` (`effectiveMassSq_field_identity`).
2. **Unbroken $N=2$ SUSY of $H(\omega, \omega, 0, 0)$**:
   - Constructed explicit supercharges `susyQ1Schwartz`, `susyQ2Schwartz` and grading `susyGradingSchwartz` satisfying $Q_1^2 = Q_2^2 = H(\omega, \omega, 0, 0)$, $\{Q_1, Q_2\} = 0$, $\{\Gamma, Q_j\} = 0$, $\Gamma^2 = 1$, and annihilating the ground state $(0, \psi_0)$ (`susyQ1Schwartz_sq`, `susyQ2Schwartz_sq`, `susyQ1_susyQ2_anticomm`, `susyQ1_annihilates_ground`, `susyQ2_annihilates_ground`).
   - Proved `spectrum (rabiModelH hbar ω 0 0) = {n ħ ω | n ∈ ℕ}` with simple zero-energy ground state (`finrank = 1`, `rabiModelH_free_ground_zero_simple`) and 2-fold degenerate excited doublets (`finrank = 2`, `rabiModelH_free_excited_deg_two`).
3. **Strong-Coupling Limit (`g → ∞`) & SUSY No-Go Theorem (`eq:approx1`, `eq:approx2`)**:
   - Proved `eq:approx1` for $C = 0$ in the norm-resolvent sense (`tendsto_norm_resolvent_diff_approx1`, `tendsto_norm_resolvent_diff_approx1_ofReal`), yielding spontaneous $N=2$ SUSY breaking (`spontaneous_susy_breaking_bosonLimit`).
   - Proved `eq:approx2` for $C > 0$ both unshifted (`tendsto_norm_resolvent_strongCouplingShiftedH_zero_pos_C`, `tendsto_norm_resolvent_diff_approx2`) and zero-point-shifted (`tendsto_norm_resolvent_conj_strongCouplingZeroPoint`, `tendsto_norm_resolvent_diff_approx2ZeroPoint`) to the rank-2 limiting resolvent `nogoLimitResolvent`.
   - Proved the no-go theorem `nogo_ground_splitting_and_higher_escape`: the two lowest eigenvalues converge to $\mp \hbar\omega/2$ with positive splitting $\hbar\omega > 0$ while all higher eigenvalues escape to $+\infty$.
4. **Cai *et al.* Avoidance Limit (`r → 1`, `eq:approx3`) & Energy Gap**:
   - Proved `eq:approx3` norm-resolvent convergence (`tendsto_norm_resolvent_caiShiftedH`, `tendsto_norm_resolvent_caiShiftedH_ofReal`) as $r \to 1$ in $[0, 1]$ with $\omega[r] \to \omega[1] = 0$.
   - Proved spectral convergence of eigenvalue pairs $E_1(r), E_2(r) \to \hbar\widetilde{\omega}[1](n + 1/2)$ with total multiplicity $2$ (`caiAvoidance_eigenvalue_pair_convergence`) and strict increase of the ground energy and doublet spacing for $C > 0$ (`caiAvoidance_energy_gap_increase`).
   - Included concrete unconditional parameter and spectral witnesses matching Figs. 1 and 2 ($\hbar = 1$, $\omega = 6.2832$, $g_0 = 6.2832$, $C \in \{0, 0.3770\}$).

## Modules

- `Papers/arxiv-2209.04546.lean` — Top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv-2209.04546/SpinAndBoson.lean` — 1-mode bosonic Fock space $L^2(\mathbb{R})$, 2-level spin space $\mathbb{C}^2$, Pauli/ladder operators, and Schwartz-space ladder operators.
- `Papers/arxiv-2209.04546/Unitaries.lean` — Bosonic displacement unitaries $D(\alpha)$, Hopfield–Bogoliubov squeezing unitaries $U_{A^2}$, and spin-dependent displacement unitaries $U(\alpha)$.
- `Papers/arxiv-2209.04546/RabiOperators.lean` — Self-adjoint boson number operator $a^\dagger a + 1/2$, doubled spin-boson number operator, and essential self-adjointness on the Schwartz core.
- `Papers/arxiv-2209.04546/Hamiltonian.lean` — Quantum Rabi Hamiltonian $H(\omega_a, \omega_c, g, C)$ with $A^2$-term (`eq:hamiltonian_0`), Hopfield–Bogoliubov transformation (`eq:hb-trans`), and spin-displacement transformation (`eq:ut`).
- `Papers/arxiv-2209.04546/ResolventLimits.lean` — Norm-resolvent convergence theorems under weak-operator-topology decay and strong unitary convergence.
- `Papers/arxiv-2209.04546/StrongCoupling.lean` — Strong-coupling (`g → ∞`) parameter asymptotics, $C = 0$ norm-resolvent limit (`eq:approx1`), and unshifted $C > 0$ limit (`eq:approx2`).
- `Papers/arxiv-2209.04546/StrongCouplingNoGo.lean` — Zero-point-shifted $C > 0$ norm-resolvent limit (`eq:approx2`), rank-2 limiting resolvent, and strong-coupling SUSY no-go theorem.
- `Papers/arxiv-2209.04546/CaiAvoidance.lean` — Cai *et al.* path $\omega[r] \to 0$ and norm-resolvent convergence (`eq:approx3`) as $r \to 1$.
- `Papers/arxiv-2209.04546/SpectralConvergence.lean` — Riesz-projection spectral convergence for simple and two-fold degenerate eigenvalues in the norm-resolvent sense.
- `Papers/arxiv-2209.04546/SUSYSpectrum.lean` — Unbroken $N=2$ SUSY of $H(\omega, \omega, 0, 0)$, spontaneous $N=2$ SUSY breaking of limiting Hamiltonians, Cai *et al.* spectral convergence, and $A^2$-induced energy gap increase.

## Formalization Notes

None.
