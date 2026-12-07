# Controlled Continuous $g$-Frames and Their Duals in Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Controlled continuous $g$-frames and their duals in Hilbert spaces"* by
Mohamed Rossafi, Fakhr-dine Nhari, and P. Sam Johnson (`arXiv:2210.13211`). All declarations live
in `namespace Papers.arxiv_2210_13211` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Mohamed Rossafi, Fakhr-dine Nhari, and P. Sam Johnson, *"Controlled continuous $g$-frames
and their duals in Hilbert spaces"*, `arXiv:2210.13211` (`main.tex`).

All counterexamples below are proved under standard Lean axioms in
`Papers/arxiv_2210_13211/Errata.lean` on genuine Hilbert spaces (`ℝ`, `EuclideanSpace ℝ (Fin 2)`,
`EuclideanSpace ℂ (Fin 2)`, and `lp (fun _ : ℕ ↦ ℂ) 2`) satisfying every standing hypothesis of
the paper (`P, Q ∈ GL⁺(H)`).

### 1. Section 1, Controlled Frame Operator Positivity and Section 2, Theorems 2.1–2.3, 2.6, and 2.7 (`main.tex` L189, L205–258, L295–326)

- **Source location (`arXiv:2210.13211`)**: Section 1, p. 3 (`main.tex` L189), claiming
  $S_{P\Lambda Q} = Q S_\Lambda P$ is positive and invertible for any $(P, Q)$-controlled
  continuous $g$-frame; Section 2, Theorem 2.1 (`main.tex` L205–236), Theorem 2.2 (`main.tex`
  L237–252), Theorem 2.3 (`main.tex` L253–258), Theorem 2.6 (`main.tex` L295–312), and Theorem 2.7
  (`main.tex` L314–326).
- **Note**:
  1. For general $P, Q \in GL^+(H)$, neither $PQ$ nor $Q S_\Lambda P$ need be self-adjoint or
     positive unless $P$ and $Q$ commute with each other and with the frame operator $S_\Lambda$. In
     the proofs of Theorems 2.1–2.3 (`main.tex` L210, L218, L233, L245), identities such as
     $(PQ)^{1/2} = P^{1/2} Q^{1/2}$, $Q S_\Lambda P = S_\Lambda PQ$, and
     $Q S_\Lambda P = (PQ)^{1/2} S_\Lambda (PQ)^{1/2}$ are used without assuming commutativity.
     Without commutativity with $S_\Lambda$, even when $P$ and $Q$ commute with each other and
     $PQ = 9 I_H$:
     - Over $\mathbb{R}$, $\int_\Omega \langle \Lambda_w P f, \Lambda_w Q f \rangle\,d\mu(w)$ can
       take strictly negative values for a continuous $g$-frame $\Lambda$ that is simultaneously
       $((PQ)^{1/2}, (PQ)^{1/2})$-controlled, $(PQ, I_H)$-controlled, and $(QP, I_H)$-controlled.
     - Over $\mathbb{C}$, $\int_\Omega \langle \Lambda_w P f, \Lambda_w Q f \rangle\,d\mu(w)$ can
       have non-zero imaginary part.
     (The forward implication of Theorem 2.1—that every $(P, Q)$-controlled continuous $g$-frame is
     a continuous $g$-frame—does hold unconditionally without commutativity via Cauchy–Schwarz.)
  2. In Theorem 2.6 (`main.tex` L295–312), $\{P u_{w,v}\}$ is unconditionally a
     $QP^{-1}$-controlled continuous vector frame (`IsControlledContinuousFrame`, matching
     Definition 1.2 without commutativity), because $QP^{-1} \in GL(H)$. However, under the
     $g$-frame formulation of Definition 1.4 (`IsControlledContinuousGFrame` for `scalarGFamily`),
     the controller $QP^{-1}$ must lie in $GL^+(H)$, which fails when $P$ and $Q$ do not commute;
     moreover, $\{P u_{w,v}\}$ via `scalarGFamily` can fail to be a $(QP^{-1}, 1)$-controlled
     continuous $g$-frame even when $\Lambda$ is a $(P, Q)$-controlled continuous $g$-frame.
- **Lean counterexamples**: `Papers.arxiv_2210_13211.errata_sec2_noncommute_real`,
  `Papers.arxiv_2210_13211.errata_sec2_nonreal_complex`, and
  `Papers.arxiv_2210_13211.errata_thm_2_6_gframe_noncommute` in `Errata.lean`.
- **Amended Lean statements**:
  - `IsControlledContinuousGFrame.isContinuousGFrame_of_isUnit` (unconditional forward direction
    in `Characterizations.lean`),
  - `theorem_2_6_vector_bounds_iff` and `theorem_2_6_vector_iff` (unconditional vector-frame
    equivalence in `Characterizations.lean`),
  - `isSelfAdjoint_controlledGFrameCLM_of_commute` and
    `isStrictlyPositive_controlledGFrameCLM_of_commute` (`ControlledOperators.lean`),
  - `isControlledContinuousGFrameWithBounds_imp_bounds_of_commute`, `theorem_2_1_iff`,
    `theorem_2_2_iff`, `theorem_2_3_iff`, `theorem_2_3_qp_iff`, `theorem_2_6_iff`,
    `theorem_2_7_tfae`, and `theorem_2_7_bounds` (`Characterizations.lean`, under `Commute P Q`,
    and `Commute P (contGFrameCLM he μ Λ)`, `Commute Q (contGFrameCLM he μ Λ)`).

### 2. Section 1, Example 1.5 (`main.tex` L191–195)

- **Source location (`arXiv:2210.13211`)**: Section 1, Example 1.5 (`main.tex` L191–195).
- **Note**: Example 1.5 sets $\Lambda_w = (\cos w, \sin w)^\top$ for
  $w \in [0, 2\pi]$ and $2 \times 2$ positive definite matrices $P, Q$, and asserts that
  $\{P \Lambda_w Q\}$ is a $(P, Q)$-controlled continuous $g$-frame for $\mathbb{R}^2$. As a
  $2 \times 1$ column vector (or $1 \times 2$ row functional), $P \Lambda_w Q$ is dimensionally
  incompatible with $2 \times 2$ matrices on both sides; moreover:
  1. Interpreting $\Lambda_w$ as the $2 \times 2$ diagonal operator $\operatorname{diag}(\cos w, \sin w)$
     on $\mathbb{R}^2$, there exist commuting positive definite $2 \times 2$ matrices $P, Q$ for
     which the controlled integral of $\{P \Lambda_w Q\}_w$ takes strictly negative values.
  2. Interpreting $\Lambda_w$ as the scalar functional $(x_0, x_1) \mapsto x_0 \cos w + x_1 \sin w$
     as a $(P, Q)$-controlled continuous $g$-frame (`example_1_5_repaired`), non-commuting positive
     definite $2 \times 2$ matrices $P, Q$ can also make the controlled integral strictly negative.
- **Lean counterexamples**: `Papers.arxiv_2210_13211.errata_example_1_5_diagTrigOp` and
  `Papers.arxiv_2210_13211.errata_example_1_5_trigFunctional_noncommute` in `Errata.lean`.
- **Amended Lean statements**: `example_1_5_repaired` (scalar functional
  $\Lambda_w(x_0, x_1) = x_0 \cos w + x_1 \sin w$ with commuting $P, Q \in GL^+(\mathbb{R}^2)$)
  and `example_1_5_diagonal_repaired` ($\{P\,\operatorname{diag}(\cos w, \sin w)\,P\}_w$ as a
  $(P, P)$-controlled continuous $g$-frame for any $P \in GL^+(\mathbb{R}^2)$) in
  `ControlledOperators.lean`.

### 3. Section 3, Theorem 3.3 (`main.tex` L347–368)

- **Source location (`arXiv:2210.13211`)**: Section 3, Theorem 3.3 (`main.tex` L347–368).
- **Note**: Theorem 3.3 assumes that $S_{P\Lambda\Gamma Q}$ is bounded below
  ($\|S_{P\Lambda\Gamma Q} f\| \ge \lambda \|f\|$ with $\lambda > 0$) and concludes that both
  $\{\Lambda_w\}_w$ and $\{\Gamma_w\}_w$ are controlled continuous $g$-frames. The conclusion for
  $\{\Gamma_w\}_w$ holds unconditionally with lower bound $\lambda^2 / B_\Lambda$. For
  $\{\Lambda_w\}_w$, however, the proof (`main.tex` L364–367) infers that
  $S_{P\Lambda\Gamma Q}^* = S_{Q\Gamma\Lambda P}$ is also bounded below; in infinite-dimensional
  Hilbert spaces an isometric (non-surjective) operator such as the unilateral right shift is
  bounded below by $1$ while its adjoint has non-trivial kernel.
- **Lean counterexample**: `Papers.arxiv_2210_13211.errata_thm_3_3_infinite_dim` in `Errata.lean`
  (on $\ell^2(\mathbb{N}; \mathbb{C})$ with counting measure and $P = Q = I$, where
  $S_{P\Lambda\Gamma Q}$ is the unilateral right shift and $\Lambda_n(e_0) = 0$ for all $n$).
- **Amended Lean statements**: `theorem_3_3_right_bounds` and `theorem_3_3_right_unconditional`
  (unconditional conclusion for $\Gamma$), together with `theorem_3_3_repaired_bounds` and
  `theorem_3_3_repaired` (two-sided conclusion when `DenseRange (controlledDualGFrameCLM he μ P Q Λ Γ)`
  holds) in `Duals.lean`.

### 4. Section 3, Theorem 3.4(4) Over Real Hilbert Spaces (`main.tex` L369–407)

- **Source location (`arXiv:2210.13211`)**: Section 3, Theorem 3.4, condition (4) (`main.tex`
  L375, L388–405).
- **Note**: Condition (4) characterizes $S_{P\Lambda\Gamma Q} = I_H$ via the
  quadratic identity $\|f\|^2 = \int_\Omega \langle \Lambda_w P f, \Gamma_w Q f \rangle\,d\mu(w) =
  \int_\Omega \langle \Gamma_w Q f, \Lambda_w P f \rangle\,d\mu(w)$ for all $f \in H$, using complex
  polarization with $\pm i g$ (`main.tex` L396–405). Over a real Hilbert space, adding a non-zero
  skew-adjoint operator preserves $\langle T f, f \rangle = \|f\|^2$ for all $f$ while
  $T \ne I_H$. (Conditions (1)–(3) are equivalent over both $\mathbb{R}$ and $\mathbb{C}$.)
- **Lean counterexample**: `Papers.arxiv_2210_13211.errata_thm_3_4_real_polarization` in
  `Errata.lean`.
- **Amended Lean statements**: `theorem_3_4_tfae_rclike` (3-way equivalence of (1)–(3) over any
  `RCLike` scalar field) and `theorem_3_4_tfae_complex` (full 4-way equivalence of (1)–(4) over
  $\mathbb{C}$) in `Duals.lean`.

### 5. Section 3, Theorem 3.5 Synthesis-Operator Equivalence (`main.tex` L408–425)

- **Source location (`arXiv:2210.13211`)**: Section 3, Theorem 3.5 (`main.tex` L408–425).
- **Note**:
  1. For $Q = P$, the characterization of $(P, P)$-controlled $B$-$g$-Bessel families via bounded
     synthesis $\|T_{P\Lambda P}\| \le \sqrt{B}$ holds without operator commutativity (requiring
     $\sigma$-finiteness of $\mu$ so that $\ell^2(\{H_w\}_w)$ exhausts $\Omega$—on non-$\sigma$-finite
     measure spaces such as $(\{\star\}, \infty \cdot \delta_\star)$, $\ell^2(\{H_w\}_w) = \{0\}$
     makes the synthesis operator trivially bounded by $0$ even when $\Lambda_\star = I_H$ is not
     Bessel).
  2. For general $P, Q \in GL^+(H)$ with $Q \ne P$, even when $P$ and $Q$ commute with each
     other and $\Lambda$ is an ordinary continuous $g$-frame, boundedness of
     $T_{P\Lambda Q} = (PQ)^{1/2} T_\Lambda$ with $\|T_{P\Lambda Q}\| \le \sqrt{B}$ does not
     imply $(P, Q)$-controlled $B$-$g$-Besselness when $P, Q$ do not commute with $S_\Lambda$ (over
     $\mathbb{C}$, the controlled integral need not be real; over $\mathbb{R}$, it can exceed
     $\|T_{P\Lambda Q}\|^2 \|f\|^2$).
- **Lean counterexamples**: `Papers.arxiv_2210_13211.errata_thm_3_5_noncommute`,
  `Papers.arxiv_2210_13211.errata_thm_3_5_noncommute_real`, and
  `Papers.arxiv_2210_13211.errata_thm_3_5_not_sigmaFinite` in `Errata.lean`.
- **Amended Lean statements**: `isContinuousGBesselWithBound_of_weak_synthesis`,
  `theorem_3_5_self_iff` (unconditional $Q = P$ case under `[SigmaFinite μ]`), and
  `theorem_3_5_commute_iff` (general commuting `(P, Q)` case under `[SigmaFinite μ]`,
  `Commute P Q`, `Commute P (contGFrameCLM he μ Λ)`, and `Commute Q (contGFrameCLM he μ Λ)`) in
  `Duals.lean`.

### 6. Section 3, Theorem 3.6 Atomic Dirac-Section Formula (`main.tex` L426–462)

- **Source location (`arXiv:2210.13211`)**: Section 3, Theorem 3.6 (`main.tex` L426–462).
- **Note**: The general operator characterization of $(P, Q)$-controlled dual
  $g$-frames—namely $U T_{P\Lambda P}^* = I_H$ with $U = T_{Q\Gamma Q}$—holds on every measure
  space $(\Omega, \mu)$ (`theorem_3_6_leftInverse_iff`). However, the pointwise characterization
  $Q \Gamma_w^* e_{w,v} = U(e_{w,v} \delta_w)$ (`main.tex` L429) treats $e_{w,v} \delta_w$ as a
  non-zero element of $\ell^2(\{H_w\}_w)$ satisfying $T_{Q\Gamma Q}(y \delta_w) = Q \Gamma_w^* y$.
  For a general measure, $T_{Q\Gamma Q}(y \delta_w) = \mu(\{w\}) \cdot Q \Gamma_w^* y$
  (`controlledGSynthesisCLM_diracFiberSection`), and on measures with a non-atomic component where
  points satisfy $\mu(\{w\}) = 0$, the section $e_{w,v} \delta_w$ vanishes in $\ell^2(\{H_w\}_w)$
  even when a continuous orthonormal basis exists (`IsContinuousOrthonormalBasis`). The exact
  pointwise identity holds when singletons are measurable atoms of measure $1$ (such as counting
  measure `Measure.count`).
- **Lean counterexample**: `Papers.arxiv_2210_13211.errata_thm_3_6_continuous_measure` in
  `Errata.lean`.
- **Amended Lean statements**: `theorem_3_6_leftInverse_iff` (arbitrary $(\Omega, \mu)$),
  `controlledGSynthesisCLM_diracFiberSection`, `theorem_3_6_basis_iff` (unit-atom measures along
  `IsContinuousOrthonormalBasis`), `theorem_3_6_count_basis_iff`, and `theorem_3_6_count_iff` in
  `Duals.lean`.

### 7. Section 3, Theorem 3.7 Canonical Dual Order (`main.tex` L463–498)

- **Source location (`arXiv:2210.13211`)**: Section 3, Theorem 3.7 (`main.tex` L464–468, L477,
  L491).
- **Note**: Theorem 3.7 writes the canonical $P$-controlled dual term as
  $\Lambda_w S_{P\Lambda P}^{-1} P f$ (`main.tex` L466). Substituting $T = 0$ into the duality
  integral yields
  $\int_\Omega P \Lambda_w^* \Lambda_w S_{P\Lambda P}^{-1} P f\,d\mu(w) =
  P S_\Lambda S_{P\Lambda P}^{-1} P f = P S_\Lambda P^{-1} S_\Lambda^{-1} f$, which equals $f$ for
  all $f \in H$ if and only if $P$ commutes with $S_\Lambda$. For general $P \in GL^+(H)$, the
  unconditional canonical $P$-controlled dual is $\Lambda_w P S_{P\Lambda P}^{-1} f$, for which
  $P S_\Lambda P S_{P\Lambda P}^{-1} = S_{P\Lambda P} S_{P\Lambda P}^{-1} = I_H$ always holds and
  agrees with $\Lambda_w S_{P\Lambda P}^{-1} P f$ whenever $P$ commutes with $S_\Lambda$.
- **Lean counterexample**: `Papers.arxiv_2210_13211.errata_thm_3_7_canonical_noncommute` in
  `Errata.lean`.
- **Amended Lean statements**: `canonicalPControlledDual`,
  `isPControlledContinuousDualGFrame_canonicalPControlledDual`, `theorem_3_7_of_operator`,
  `theorem_3_7_to_operator`, `theorem_3_7_iff` (general measure-space biconditional with
  $\Lambda_w P S_{P\Lambda P}^{-1}$), and `theorem_3_7_count_iff`, paired with
  `canonicalPControlledDual_eq_paper_of_commute`, `theorem_3_7_of_operator_commute`,
  `theorem_3_7_commute_iff`, and `theorem_3_7_count_commute_iff` (using
  $\Lambda_w S_{P\Lambda P}^{-1} P$ when $P$ commutes with $S_\Lambda$) in `Duals.lean`.

## Source & Attribution

- **Title**: *Controlled continuous $g$-frames and their duals in Hilbert spaces*
- **Author(s)**: Mohamed Rossafi, Fakhr-dine Nhari, P. Sam Johnson
- **Copyright**: Copyright © 2022 Mohamed Rossafi, Fakhr-dine Nhari, P. Sam Johnson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13211 (`arXiv:2210.13211v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Carriers

Every definition and theorem is stated on canonical Hilbert-space and direct-integral carriers:

- Direct integrals $\ell^2(\{H_w\}_w)$ of measurable Hilbert-space bundles are modeled via
  `InnerProductSpace.FiberDirectIntegralL2`, together with `exists_isMeasurableFiberSeq_closedSubspaces`
  constructing Dixmier measurable fiber sequences from closed subspaces of a separable Hilbert
  space via orthogonal projections.
- Continuous $g$-Bessel families, continuous $g$-frames, and their analysis, synthesis, frame, and
  mixed frame operators are built on `InnerProductSpace.IsContinuousGBessel`,
  `InnerProductSpace.IsContinuousGFrame`, `InnerProductSpace.contGAnalysisCLM`,
  `InnerProductSpace.contGSynthesisCLM`, `InnerProductSpace.contGFrameCLM`, and
  `InnerProductSpace.contGMixedFrameCLM`.
- Positive invertible operators $P, Q \in GL^+(H)$ and their continuous functional calculus square
  roots $(PQ)^{1/2}$ and $(PQ)^{-1/2}$ are modeled via `IsStrictlyPositive`, `CFC.sqrt`, and
  `ContinuousLinearMap.invSqrt`.

Where a compiled statement in `arXiv:2210.13211` omits an operator-commutativity, dense-range,
complex-field, σ-finiteness, or unit-atom hypothesis needed for mathematical validity, the
formalization provides both the unconditional results that hold as written and the sharp repaired
statements with explicit hypotheses, accompanied by compiling Hilbert-space counterexamples in
`Errata.lean` and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (`main.tex` L115–175) | Closed subspaces, Lemma 1.1, Definitions 1.2–1.4 | `Papers/arxiv_2210_13211/Preliminaries.lean` | `exists_isMeasurableFiberSeq_closedSubspaces`, `lemma_1_1_tfae`, `IsControlledContinuousFrame`, `existsUnique_contGFrameCLM`, `IsControlledContinuousGBessel`, `IsControlledContinuousGFrame` |
| Section 1 (`main.tex` L177–195) | Controlled analysis/synthesis/frame operators, Example 1.5 | `Papers/arxiv_2210_13211/ControlledOperators.lean` | `controlledGAnalysisCLM`, `controlledGSynthesisCLM`, `controlledGFrameCLM`, `controlledGFrameCLM_eq_synthesis_comp_analysis`, `isStrictlyPositive_controlledGFrameCLM_of_commute`, `example_1_5_repaired`, `example_1_5_diagonal_repaired`, `exists_controlledContinuousGFrame_lp` |
| Section 2 (`main.tex` L201–326) | Theorems 2.1–2.3, Definition 2.4, Theorems 2.5–2.7 | `Papers/arxiv_2210_13211/Characterizations.lean` | `IsControlledContinuousGFrame.isContinuousGFrame_of_isUnit`, `isControlledContinuousGFrameWithBounds_imp_bounds_of_commute`, `theorem_2_1_iff`, `theorem_2_2_iff`, `theorem_2_3_iff`, `IsContinuousOrthonormalBasis`, `isContinuousOrthonormalBasis_lp_count`, `theorem_2_5_iff`, `theorem_2_6_vector_iff`, `theorem_2_6_iff`, `theorem_2_7_tfae`, `theorem_2_7_bounds` |
| Section 3 (`main.tex` L327–498) | Definitions 3.1–3.2, Theorems 3.3–3.7 | `Papers/arxiv_2210_13211/Duals.lean` | `controlledDualGFrameCLM`, `IsControlledContinuousDualGFrame`, `IsPControlledContinuousDualGFrame`, `theorem_3_3_right_bounds`, `theorem_3_3_repaired`, `theorem_3_4_tfae_rclike`, `theorem_3_4_tfae_complex`, `theorem_3_4_frames`, `isContinuousGBesselWithBound_of_weak_synthesis`, `theorem_3_5_self_iff`, `theorem_3_5_commute_iff`, `theorem_3_6_leftInverse_iff`, `theorem_3_6_basis_iff`, `canonicalPControlledDual`, `theorem_3_7_iff`, `theorem_3_7_commute_iff`, `theorem_3_7_count_iff` |
| Companion Counterexamples | Counterexamples for amended statements | `Papers/arxiv_2210_13211/Errata.lean` | `errata_example_1_5_diagTrigOp`, `errata_example_1_5_trigFunctional_noncommute`, `errata_sec2_noncommute_real`, `errata_sec2_nonreal_complex`, `errata_thm_2_6_gframe_noncommute`, `errata_thm_3_3_infinite_dim`, `errata_thm_3_4_real_polarization`, `errata_thm_3_5_noncommute`, `errata_thm_3_5_noncommute_real`, `errata_thm_3_5_not_sigmaFinite`, `errata_thm_3_6_continuous_measure`, `errata_thm_3_7_canonical_noncommute` |
