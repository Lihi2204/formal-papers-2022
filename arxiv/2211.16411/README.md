# On The Physical Non-Equivalence of Chiral Bases (`arXiv:2211.16411v1`)

Lean 4 formalization of **T. B. Watson and Z. E. Musielak**, *"On The Physical Non-Equivalence of Chiral Bases"* (`arXiv:2211.16411v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope & Status Notice**: All foundational Dirac and Chiral Dirac definitions, unitary chiral intertwining, plane-wave spinor solutions, rest-frame parity relations, and mixed-parity projections in `main.tex` are formalized faithfully. However, the key Section 3 claims asserting parity-eigenstate CDE solutions (`main.tex:130-135`), inverse chiral-rotation identities (`main.tex:153-160`), and the nonexistence of a unitary transformation (`main.tex:165-167`, `main.tex:35-37`, Footnote 2) are mathematically false under the paper's standing assumptions and are formally **refuted** in `Papers/arxiv_2211_16411/ClaimRefutations.lean`. Downstream QFT and Poincaré-representation conclusions (`main.tex:169-171`, `main.tex:24`, `main.tex:79-80`) that rely on those refuted statements are omitted.

## Source & Attribution

- **Title**: *On The Physical Non-Equivalence of Chiral Bases*
- **Author(s)**: T. B. Watson, Z. E. Musielak
- **Copyright**: Copyright © 2022 T. B. Watson, Z. E. Musielak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16411 (`arXiv:2211.16411v1`); arXiv hep-th (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Refuted result**: Section 3 Proposition 3.1 (`main.tex:130-135`, `arXiv:2211.16411v1`) — unnumbered rest-frame parity-eigenstate CDE ansatz in Section 3, disproved in `Papers.arxiv_2211_16411.psiA_not_cde_solution` and `Papers.arxiv_2211_16411.psiB_not_cde_solution` under standard Lean axioms (showing $\psi^A(x; \alpha)$ and $\psi^B(x; \alpha)$ equal the $\alpha = 0$ Dirac solutions $u_s(0;0)e^{-imt}$ and $v_s(0;0)e^{+imt}$ via `psiA_eq_rest_diracU`, `psiB_eq_rest_diracV` and fail the CDE whenever $\cos \alpha \neq 1$, strengthened by `rest_positiveEnergy_parityEigen_cde_eq_zero` and `field_positiveEnergy_parityEigen_cde_eq_zero`; see [Formalization Notes](#formalization-notes) §1).
- **Refuted result**: Section 3 Proposition 3.2 (`main.tex:153-160`, `arXiv:2211.16411v1`) — unnumbered inverse chiral-rotation identities in Section 3, disproved in `Papers.arxiv_2211_16411.psiA0_exponent_mismatch`, `Papers.arxiv_2211_16411.psiB0_exponent_mismatch`, `Papers.arxiv_2211_16411.psiA0_trig_mismatch`, `Papers.arxiv_2211_16411.psiB0_trig_mismatch`, `Papers.arxiv_2211_16411.psiA0Claimed_not_de_solution`, `Papers.arxiv_2211_16411.psiA0Mid_not_de_solution`, `Papers.arxiv_2211_16411.psiA0Expanded_not_de_solution`, `Papers.arxiv_2211_16411.psiB0Claimed_not_de_solution`, `Papers.arxiv_2211_16411.psiB0Mid_not_de_solution`, and `Papers.arxiv_2211_16411.psiB0Expanded_not_de_solution` under standard Lean axioms (see [Formalization Notes](#formalization-notes) §2).
- **Refuted result**: Section 3 Theorem 3.3 (`main.tex:165-167`, `arXiv:2211.16411v1`) — unnumbered italicized no-unitary-equivalence statement in Section 3 (summarized at `main.tex:35-37`), disproved in `Papers.arxiv_2211_16411.cde_parity_unitary_counterexample_pi` and `Papers.arxiv_2211_16411.refute_no_unitary_at_nonzero_alpha` under standard Lean axioms (at $\alpha = \pi \neq 0$, `restPosCDEParitySet diracGamma m Real.pi lam` is nonempty and $U(-\pi) = -i \gamma^5 \neq 1$ maps it bijectively onto `restPosDiracSet diracGamma m` via `unitary_equivalence_at_pi`; see [Formalization Notes](#formalization-notes) §3).
- **Refuted result**: Section 3 Corollary 3.4 (`main.tex:166-167`, `arXiv:2211.16411v1`) — Footnote 2 triviality exception at $\alpha = 0$, disproved in `Papers.arxiv_2211_16411.refute_no_unitary_except_identity_at_zero` under standard Lean axioms (for every valid parity phase $\lambda \in \{1, -1, i, -i\}$, $\hat{P} = \lambda \gamma^0 \neq 1$ maps `restPosCDEParitySet diracGamma m 0 lam` bijectively onto `restPosDiracSet diracGamma m` via `unitary_equivalence_at_zero_by_parity`; see [Formalization Notes](#formalization-notes) §3).

**Downstream results not formalized (depend on refuted Section 3 Theorem 3.3, `main.tex:165-167`, disproved in `Papers.arxiv_2211_16411.refute_no_unitary_at_nonzero_alpha`)**: Section 3 physical-inequivalence and QFT formulation conclusions (`main.tex:169-171`), together with summary statements (`main.tex:24`, `main.tex:79-80`). Conditional proofs assuming the refuted claims are intentionally omitted; all sound Dirac, CDE, parity, and covariant-equivalence results (`unitary_equivalence_at_pi`, `unitary_equivalence_at_zero_by_parity`, `covariant_parity_unitary_equivalence`) are proved in full.

**Standing-hypothesis non-vacuity**: Verified in `Papers.arxiv_2211_16411.standing_hypotheses_nonvacuous`, exhibiting concrete values (`diracGamma`, $m = 1$, $\alpha = \pi/2$, $\lambda = 1$, $s = 0$) satisfying all standing hypotheses and non-eigenspinor witnesses simultaneously.

## Module Map & Coverage

| Module | Contents & Source Correspondence (`arXiv:2211.16411v1`) |
| :--- | :--- |
| [DiracAlgebra.lean](Papers/arxiv_2211_16411/DiracAlgebra.lean) | Minkowski metric `minkowskiMetric` (`+,-,-,-`), Clifford algebra structure `DiracMatrices`, chirality matrix `γ5`, involution exponential Euler identity `exp_smul_of_sq_eq_one`, `chiralFactor`, unitary `chiralRotation`, and standard representation `diracGamma` via `TauCeti.pauli`. |
| [ChiralDirac.lean](Papers/arxiv_2211_16411/ChiralDirac.lean) | `SpinorField`, `partialDeriv`, `diracOp`, `chiralDiracOp` (, `main.tex:44-50`), unitary equivalence `solvesCDE_chiralRotation_iff` (`main.tex:96-101`), `slash`, and explicit plane-wave solutions `psiPlus0`, `psiMinus0`, `psiPlusAlpha`, `psiMinusAlpha` (`main.tex:84-118`). |
| [ParityProperties.lean](Papers/arxiv_2211_16411/ParityProperties.lean) | Valid parity phases `IsParityPhase`, unitary spinor/field parity operators `paritySpinorOp`/`parityFieldOp`, rest-frame parity relations (`main.tex:119-128`), orthogonal projectors `posParityProj`/`negParityProj`, mixed-parity splitting (`Energy_Parity_Diagram.png`, `main.tex:137-147`), and non-eigenstate proofs for $\sin \alpha \neq 0$. |
| [CDEParityTriviality.lean](Papers/arxiv_2211_16411/CDEParityTriviality.lean) | Rest-frame solution sets `restPosDiracSet` and `restPosCDEParitySet`, plus triviality of fixed-parity positive-energy CDE eigenstates when $\sin \alpha \neq 0$ (both rest-frame plane waves and general stationary separable fields). |
| [UnitaryEquivalence.lean](Papers/arxiv_2211_16411/UnitaryEquivalence.lean) | Automatic parity eigenstates at odd multiples $(2k+1)\pi$, unitary bijections at $\alpha = \pi$ (`U(\mp\pi)`) and $\alpha = 0$ (`\hat{P} = \lambda \gamma^0`), and covariant-parity unitary equivalence `covariant_parity_unitary_equivalence` under $U(\alpha) \hat{P} U(-\alpha)$ for all $\alpha \in \mathbb{R}$. |
| [ClaimRefutations.lean](Papers/arxiv_2211_16411/ClaimRefutations.lean) | Explicit refutations of `main.tex:130-135`, `153-160`, `165-167`, and `35-37`, plus `standing_hypotheses_nonvacuous`. |

**Conventions & Non-Theorem Prose**: Following `main.tex:119-120`, intrinsic parity in `main.tex:88-95` is tested in the rest frame $p = 0$ (`paritySpinorOp_rest_diracU`/`V`, `parityFieldOp_rest_psiPlus0`/`Minus0`). Similarly, `main.tex:123-124` suppresses the parity phase factor $\lambda \in \{\pm 1, \pm i\}$ from `main.tex:120` (implicitly setting $\lambda = 1$); `paritySpinorOp_rest_chiralU` and `paritySpinorOp_rest_chiralV` retain arbitrary `lam : ℂ`, recovering `main.tex:123-124` at $\lambda = 1$. Section 2 historical survey remarks (`main.tex:54-73`, referencing [13-20]) contain prose background rather than formal derivations in the preprint.

## Formalization Notes

This file records the mathematical discrepancies identified during the Lean 4 formalization of T. B. Watson and Z. E. Musielak, *"On The Physical Non-Equivalence of Chiral Bases"* (`main.tex`, `arXiv:2211.16411v1`). All refutations and sharp structural alternatives below are formally proved in `Papers/arxiv_2211_16411/` with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 3 Rest-Frame Parity-Eigenstate CDE Ansatz (`main.tex:130-135`)

- **Compiled source statement (`arXiv:2211.16411v1`, `main.tex:130-135`)**:
  The paper defines in the rest frame ($p = 0$):
  $$\psi^A(x; \alpha) = e^{-i\alpha\gamma^5/2} u_s(0; \alpha) e^{-imt} = u_s(0; 0) e^{-imt}, \qquad \psi^B(x; \alpha) = e^{-i\alpha\gamma^5/2} v_s(0; \alpha) e^{+imt} = v_s(0; 0) e^{+imt},$$
  presenting them as "states with well-defined intrinsic parity in the $\alpha \neq 0$ basis" and treating them at `main.tex:149-152` as solutions of the Chiral Dirac Equation (CDE) in that basis.
- **Discrepancy**:
  While the algebraic simplifications $\psi^A(x;\alpha) = u_s(0;0)e^{-imt}$ and $\psi^B(x;\alpha) = v_s(0;0)e^{+imt}$ hold (`Papers.arxiv_2211_16411.psiA_eq_rest_diracU`, `Papers.arxiv_2211_16411.psiB_eq_rest_diracV`), neither $\psi^A$ nor $\psi^B$ solves the Chiral Dirac Equation whenever $\cos \alpha \neq 1$. Applying $U(-\alpha) = e^{-i\alpha\gamma^5/2}$ removes the chiral phase of $u_s(0; \alpha)$ and returns a solution to the $\alpha = 0$ Dirac equation rather than the $\alpha$-CDE.
- **Formal refutation & structural characterization**:
  - `Papers.arxiv_2211_16411.psiA_not_cde_solution` and `Papers.arxiv_2211_16411.psiB_not_cde_solution` prove `¬ SolvesCDE diracGamma m α (psiA m α s)` and `¬ SolvesCDE diracGamma m α (psiB m α s)` for all $m > 0$, $\cos \alpha \neq 1$, and $s \in \mathrm{Fin}\ 2$.
  - Furthermore, `Papers.arxiv_2211_16411.rest_positiveEnergy_parityEigen_cde_eq_zero` and `Papers.arxiv_2211_16411.field_positiveEnergy_parityEigen_cde_eq_zero` prove that for any Dirac representation `d : DiracMatrices`, $m \neq 0$, $\sin \alpha \neq 0$, and $\lambda \neq 0$, the only rest-frame positive-energy wave (and more generally, the only stationary separable field $e^{-iEt}\varphi(\mathbf{x})$) solving the CDE and satisfying an eigenvalue equation for the unrotated parity operator $\hat{P} = \lambda \gamma^0$ is the zero field.

### 2. Section 3 Inverse Chiral-Rotation Equations (`main.tex:153-160`)

- **Compiled source statement (`arXiv:2211.16411v1`, `main.tex:153-160`)**:
  Applying $U^\dagger = e^{-i\alpha\gamma^5/2}$ to $\psi^A(x;\alpha)$ and $\psi^B(x;\alpha)$, the paper writes:
  $$\psi^A(x;0) = e^{-i\alpha\gamma^5/2}\psi^A(x;\alpha) = e^{-i\alpha\gamma^5} u_s(0;0)e^{-imt} = \left(\cos\frac{\alpha}{2}\, u_s(0;0) - i\sin\frac{\alpha}{2}\, v_{3-s}(0;0)\right)e^{-imt},$$
  and symmetrically for $\psi^B(x;0)$.
- **Discrepancy**:
  Both equalities in each display fail when $\cos(\alpha/2) \neq 1$:
  1. **Exponent mismatch**: Since $\psi^A(x;\alpha) = u_s(0;0)e^{-imt}$, applying $e^{-i\alpha\gamma^5/2}$ yields $e^{-i\alpha\gamma^5/2} u_s(0;0)e^{-imt} = (\cos(\alpha/2)u_s(0;0) - i\sin(\alpha/2)v_{3-s}(0;0))e^{-imt}$, not $e^{-i\alpha\gamma^5}u_s(0;0)e^{-imt}$.
  2. **Half-angle trigonometric mismatch**: Conversely, $e^{-i\alpha\gamma^5} u_s(0;0)e^{-imt}$ expands to $(\cos \alpha\, u_s(0;0) - i\sin \alpha\, v_{3-s}(0;0))e^{-imt}$ with angle $\alpha$, not $\alpha/2$.
  3. **Non-solution of the Dirac equation**: None of the three expressions in either chain solves the $\alpha = 0$ free Dirac equation when $\sin(\alpha/2) \neq 0$ (respectively $\sin \alpha \neq 0$), because mixing positive-parity $u_s(0;0)$ and negative-parity $v_{3-s}(0;0)$ in the same fixed-sign time-phase mode $e^{-imt}$ (or $e^{+imt}$) violates $(\gamma^0 \mp 1)w = 0$.
- **Formal refutation**:
  - `Papers.arxiv_2211_16411.psiA0_exponent_mismatch`, `Papers.arxiv_2211_16411.psiA0_trig_mismatch`, `Papers.arxiv_2211_16411.psiB0_exponent_mismatch`, `Papers.arxiv_2211_16411.psiB0_trig_mismatch`.
  - `Papers.arxiv_2211_16411.psiA0Claimed_not_de_solution`, `Papers.arxiv_2211_16411.psiA0Mid_not_de_solution`, `Papers.arxiv_2211_16411.psiA0Expanded_not_de_solution`, `Papers.arxiv_2211_16411.psiB0Claimed_not_de_solution`, `Papers.arxiv_2211_16411.psiB0Mid_not_de_solution`, `Papers.arxiv_2211_16411.psiB0Expanded_not_de_solution`.

### 3. Section 3 Main Unitary Non-Equivalence Claim & Footnote 2 (`main.tex:165-167`, `main.tex:35-37`)

- **Compiled source statement (`arXiv:2211.16411v1`, `main.tex:165-167`, `main.tex:35-37`, `main.tex:24`)**:
  > *"No unitary transformation exists which connects the set of positive-energy, parity-eigenstate solutions of the Chiral Dirac Equation to the set of positive-energy solutions of the Dirac Equation."*\
  > **Footnote 2**: *"The only exception to this is the trivial case of the identity matrix when $\alpha = 0$."*
- **Discrepancy**:
  Both the italicized claim and Footnote 2 are false under the paper's standing hypotheses ($m > 0$, $\lambda \in \{1, -1, i, -i\}$):
  1. **Nonzero chiral angle counterexample ($\alpha = \pi \neq 0$)**: At $\alpha = \pi$, the CDE mass factor becomes $m e^{-i\pi\gamma^5} = -m$, so every rest-frame positive-energy CDE solution satisfies $\gamma^0 w = -w$ and is automatically a parity eigenspinor with eigenvalue $-\lambda$ (`Papers.arxiv_2211_16411.rest_positiveEnergy_cde_at_odd_pi_is_parityEigen`). Thus `restPosCDEParitySet diracGamma m Real.pi lam` is nonempty, and the non-identity unitary transformation $U(-\pi) = -i \gamma^5 \neq 1$ maps it bijectively onto `restPosDiracSet diracGamma m` (`Papers.arxiv_2211_16411.unitary_equivalence_at_pi`, inverse `Papers.arxiv_2211_16411.unitary_equivalence_at_pi_symm`).
  2. **Non-identity unitary transformation at $\alpha = 0$ (refuting Footnote 2)**: When $\alpha = 0$, the parity-eigenstate CDE solution set coincides with `restPosDiracSet diracGamma m`, and for every valid parity phase $\lambda \in \{1, -1, i, -i\}$, the unitary parity matrix $\hat{P} = \lambda \gamma^0 \neq 1$ maps it bijectively onto itself (`Papers.arxiv_2211_16411.unitary_equivalence_at_zero_by_parity`, `Papers.arxiv_2211_16411.paritySpinorOp_diracGamma_ne_one`).
  3. **Covariant parity resolution**: Under a basis change $\psi \mapsto U(\alpha)\psi$ where the Clifford matrices $\gamma^\mu$ are held fixed, the physical parity operator transforms covariantly as $\hat{P}_\alpha = U(\alpha) \hat{P} U(-\alpha)$. For every $\alpha \in \mathbb{R}$, $U(\alpha)$ maps positive-energy parity-eigenstate Dirac solutions bijectively onto positive-energy CDE solutions that are eigenstates of $\hat{P}_\alpha$ (`Papers.arxiv_2211_16411.covariant_parity_unitary_equivalence`).
- **Formal refutation & non-vacuity**:
  - `Papers.arxiv_2211_16411.cde_parity_unitary_counterexample_pi`, `Papers.arxiv_2211_16411.refute_no_unitary_at_nonzero_alpha`, and `Papers.arxiv_2211_16411.refute_no_unitary_except_identity_at_zero`.
  - Simultaneous satisfiability of all standing hypotheses on `diracGamma` is verified in `Papers.arxiv_2211_16411.standing_hypotheses_nonvacuous`.
  - Downstream QFT and Poincaré-representation claims (`main.tex:169-171`) depend directly on `main.tex:165-167` and are omitted.
