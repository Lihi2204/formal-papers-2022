# A Three-Phase Power Flow Model and Balanced Network Analysis (`arXiv:2207.12519v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Steven H. Low, *A Three-phase Power Flow Model and Balanced Network
Analysis* (`arXiv:2207.12519v1`, 2022).

## Formalization Notes

The notes below record six mathematical statement discrepancies observed while formalizing the
compiled TeX source of Steven H. Low, *A Three-phase Power Flow Model and Balanced Network
Analysis*, [`arXiv:2207.12519v1`](https://arxiv.org/abs/2207.12519) (2022). Each item below is
backed by a compiling Lean counterexample satisfying the paper's standing assumptions and a proved
amended statement inside `namespace Papers.arxiv_2207_12519`.

1. **Missing complex conjugate in Eq. (4e) (`3PhaseBIM.tex:447`, `eq:l2landterminal.s1b`, `arXiv:2207.12519v1`)**
   - **Printed statement**: Given terminal voltage and current $(V, I)$ with $\mathbf{1}^{\sf T} I = 0$,
     Eq. (4e) writes $s^\Delta = -\mathrm{diag}(\Gamma(V I^{\sf H})\Gamma^\dag) + \beta V^\Delta$.
   - **Note**: Substituting $I^\Delta = -\Gamma^{\sf T\dag} I + \beta \mathbf{1}$ into
     $s^\Delta = \mathrm{diag}(V^\Delta I^{\Delta\sf H})$ conjugates the loop current scalar $\beta$,
     producing $\overline{\beta} V^\Delta$ rather than $\beta V^\Delta$. The two expressions differ
     whenever $\beta \notin \mathbb{R}$ and $V^\Delta \neq 0$.
   - **Counterexample**: `Papers.arxiv_2207_12519.deltaInternalPower_eq_4e_counterexample`
     (`DevicesAndLines.lean`) exhibits the balanced terminal state $V = \alpha_+$, $I = 0$,
     $V^\Delta = \Gamma \alpha_+ = (1 - \alpha)\alpha_+$, and loop current $I^\Delta = i \mathbf{1}$
     ($\beta = i$), giving $s^\Delta = -i V^\Delta \neq i V^\Delta$.
   - **Formalized statement**: `Papers.arxiv_2207_12519.deltaInternalPower_of_terminal`
     (`DevicesAndLines.lean`) proves
     $s^\Delta = -\mathrm{diag}(\Gamma(V I^{\sf H})\Gamma^\dag) + \overline{\beta} V^\Delta$.

2. **Extra minus sign in the $\Delta$-to-$Y$ current-source equivalent (`3PhaseBIM.tex:695, 699`, `remark:DYtransformation.1`, `arXiv:2207.12519v1`)**
   - **Printed statement**: Remark 4 writes $J^Y = -\Gamma^{\sf T} J^\Delta$ (and
     $J^Y = -(1 - \alpha^2) J^\Delta$ in the balanced case) for the $Y$-equivalent current source.
   - **Note**: Under Table II (`table:IdealDevicesY`) and Table III (`table:IdealDevicesD`),
     an ideal $Y$ current source imposes $I = -J^Y$, whereas a $\Delta$ current source imposes
     $I = -\Gamma^{\sf T} J^\Delta$. Matching external behavior therefore requires
     $J^Y = +\Gamma^{\sf T} J^\Delta$ (and $J^Y = +(1 - \alpha^2) J^\Delta$ when balanced). Using
     the printed minus sign flips the terminal current to $+\Gamma^{\sf T} J^\Delta$.
   - **Counterexample**: `Papers.arxiv_2207_12519.deltaCurrentSource_yEquivalent_sign_counterexample`
     (`DevicesAndLines.lean`) constructs $J^\Delta = \alpha_+$ satisfying the balanced Table III
     model where $J^Y = -\Gamma^{\sf T} J^\Delta$ produces external current $-J^Y \neq I$.
   - **Amended theorems**: `Papers.arxiv_2207_12519.deltaCurrentSource_yEquivalent` and
     `Papers.arxiv_2207_12519.deltaCurrentSource_yEquivalent_balanced`
     (`DevicesAndLines.lean`).

3. **Step 2 general internal $Y$-power formula (`3PhaseAnalysis.tex:165`, Section 3.2, `arXiv:2207.12519v1`)**
   - **Printed statement**: Step 2 writes $s_j^Y = \mathrm{diag}(V_j I_j^{\sf H})$ for
     $j \in N_v^Y \cup N_c^Y \cup N_i^Y$.
   - **Note**: By the $Y$ conversion rule (Section 2.2), $V_j^Y = V_j - \gamma_j \mathbf{1}$
     and $I_j^Y = -I_j$, so $s_j^Y = \mathrm{diag}(V_j^Y (I_j^Y)^{\sf H}) =
     -\mathrm{diag}((V_j - \gamma_j \mathbf{1}) I_j^{\sf H})$, which differs in overall sign even
     when $\gamma_j = 0$ and also shifts by $+\gamma_j \overline{I_j}$ when $\gamma_j \neq 0$.
   - **Counterexample**: `Papers.arxiv_2207_12519.step2_yPower_printed_counterexample`
     (`ThreePhaseAnalysis.lean`) with $V_j = \alpha_+$, $I_j = \alpha_+$, $\gamma_j = 0$ gives
     $s_j^Y = -\mathbf{1} \neq \mathbf{1}$.
   - **Formalized statement**: `Papers.arxiv_2207_12519.step2_yInternal_conversion`
     (`ThreePhaseAnalysis.lean`).

4. **Omitted $Y$-impedance contribution to the zero-sequence matrix in Lemma 4 and Theorem 2 (`BalancedNk.tex:479–495, 603–664`, `lemma:balanced.1`, `thm:1phiNk.C1C2`, `arXiv:2207.12519v1`)**
   - **Printed statement**: Lemma 4 (`lemma:balanced.1`) and Theorem 2 (`thm:1phiNk.C1C2`) assume
     invertibility of $A_{22}$ and $A_{22}'$ together with C1–C2, and the proof of Lemma 4 asserts
     that $\mathbf{1}^{\sf T} I_j = 0$ for all $j \notin N_v^Y$.
   - **Note**: For a $Y$-configured impedance $j \in N_i^Y$, Table V (`table:buses`) gives
     $I_j = -\epsilon_j (V_j - \gamma_j \mathbf{1})$, so $\frac{1}{3} \mathbf{1}^{\sf T} I_j =
     -\epsilon_j (\hat\gamma_j - \gamma_j)$, which adds a diagonal term $\epsilon_j$ on $N_i^Y$
     when the zero-sequence equation is formed. Consequently, the governing zero-sequence matrix is
     $A_{22}^0 := A_{22} + \mathrm{diag}(\epsilon_j \mathbf{1}_{j \in N_i^Y})$ rather than $A_{22}$.
     When $N_i^Y \neq \emptyset$, $A_{22}$ and $A_{22}'$ can both be invertible while $A_{22}^0$ is
     singular, allowing nontrivial zero-sequence voltages and currents even under C1 and C2.
     (Note: when $N_i^Y = \emptyset$, $A_{22}^0 = A_{22}$ and the unamended statements hold.)
   - **Counterexample**: `Papers.arxiv_2207_12519.lemma4_theorem2_a22_counterexample`
     (`BalancedExamples.lean:109`) constructs a 3-bus balanced path ($0 \in N_v^Y$,
     $1 \in N_i^Y$ with $\epsilon_1 = -1$, $2 \in N_i^\Delta$ with $\epsilon_2 = 1$, unit series
     admittances) where $\det A_{22} = 1$, $\det A_{22}' = 3$, and C1–C2 hold, yet $A_{22}^0$ is
     singular and $(V, I) = ((0, \mathbf{1}, \mathbf{1}), (-\mathbf{1}, \mathbf{1}, 0))$ solves
     the three-phase problem with $\gamma_2 = 1 \neq 0$.
   - **Amended theorems**: `Papers.arxiv_2207_12519.lemma4_part1_repaired`,
     `Papers.arxiv_2207_12519.lemma4_part2_repaired`,
     `Papers.arxiv_2207_12519.theorem2_perPhaseAnalysis_repaired` (plus the $N_i^Y = \emptyset$
     corollaries `lemma4_part1_of_no_impedanceY`, `lemma4_part2_of_no_impedanceY`, and
     `theorem2_perPhaseAnalysis_of_no_impedanceY`) in `PerPhaseAnalysis.lean`.

5. **Converse quantifier in the general per-phase theorem (`BalancedNk.tex:513–530`, `thm:1phiNk`, `arXiv:2207.12519v1`)**
   - **Printed statement**: Theorem 3 (`thm:1phiNk`) states that $(V, I)$ is the unique three-phase
     solution iff $V = v \otimes \alpha_+ + \tilde\gamma \otimes \mathbf{1}$ and
     $I = i \otimes \alpha_+ + \tilde\beta \otimes \mathbf{1}$ for some
     $(\tilde\gamma, \tilde\beta) \in \mathbb{C}^{2(N+1)}$.
   - **Note**: In the reverse ("if") direction, an arbitrary pair
     $(\tilde\gamma, \tilde\beta)$ need not satisfy the zero-sequence network equations or the
     zero-sequence boundary conditions $\tilde\gamma_v = \gamma_v$. As the discussion immediately
     following Theorem 3 (`BalancedNk.tex:538–541`) explains, $(\tilde\gamma, \tilde\beta)$ must be
     the unique solution of the separate per-phase zero-sequence network governed by $A_{22}^0$
     (together with invertibility of both $A_{22}^0$ and $A_{22}'$).
   - **Counterexample**: `Papers.arxiv_2207_12519.theorem3_existential_converse_counterexample`
     (`BalancedExamples.lean:258`) gives a 2-bus balanced network with $A_{22} = A_{22}^0 = A_{22}' = [1]$
     and $\gamma_0 = 1$ where taking $\tilde\gamma = \tilde\beta = 0$ fails the bus-0 device
     specification.
   - **Amended theorems**: `Papers.arxiv_2207_12519.theorem3_perPhaseAnalysis_repaired` (full
     `iff` with the unique zero-sequence solution `zeroSeqSolutionGamma`, `zeroSeqSolutionBeta`)
     and `Papers.arxiv_2207_12519.theorem3_forward_exists` (forward existential form) in
     `PerPhaseAnalysis.lean`.

6. **Sign discrepancy in Section 4.4 Step 2 balanced $Y$-internal current and power (`BalancedNk.tex:557–563, 577`, `arXiv:2207.12519v1`)**
   - **Printed statement**: For $j \in N_v^Y \cup N_c^Y \cup N_i^Y$, Section 4.4 Step 2 writes
     $I_j^Y = -I_j = -i_j \alpha_+ + \tilde\beta_j \mathbf{1}$, together with the resulting
     $+ v_j \overline{\tilde\beta_j} \alpha_+ - (\gamma_j - \tilde\gamma_j)\overline{\tilde\beta_j}\mathbf{1}$
     terms in $s_j^Y$ (and line 577 omits the minus sign in $s^Y = -v_j \overline{i_j} \mathbf{1}$).
   - **Note**: Since $I_j = i_j \alpha_+ + \tilde\beta_j \mathbf{1}$, negating $I_j$ yields
     $I_j^Y = -i_j \alpha_+ - \tilde\beta_j \mathbf{1}$ (minus on $\tilde\beta_j \mathbf{1}$), and
     consequently $s_j^Y = (-v_j \overline{i_j} + (\gamma_j - \tilde\gamma_j)\overline{\tilde\beta_j})
     \mathbf{1} - v_j \overline{\tilde\beta_j} \alpha_+ + (\gamma_j - \tilde\gamma_j)\overline{i_j}\alpha_-$.
   - **Counterexample**: `Papers.arxiv_2207_12519.step2_general_yCurrent_power_sign_counterexample`
     (`BalancedExamples.lean:308`) with $v_j = 1, i_j = 1, \gamma_j = 0, \tilde\gamma_j = 0, \tilde\beta_j = 1$
     gives $I_j^Y = -\alpha_+ - \mathbf{1} \neq -\alpha_+ + \mathbf{1}$ and
     $s_j^Y = -\mathbf{1} - \alpha_+ \neq -\mathbf{1} + \alpha_+$.
   - **Amended theorems**: `Papers.arxiv_2207_12519.step2_balanced_yInternal_general` and
     `Papers.arxiv_2207_12519.step2_balanced_yInternal_C1C2`
     (`PerPhaseAnalysis.lean`).

## Source & Attribution

- **Title**: *A Three-phase Power Flow Model and Balanced Network Analysis*
- **Author(s)**: Steven H. Low
- **Copyright**: Copyright © 2022 Steven H. Low (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2207.12519> (`arXiv:2207.12519v1`, submitted 2022-07-25);
  arXiv `math.OC` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint, translating definitions,
  statements, and proofs into formal Lean 4 code and recording six compiled-source discrepancies
  with repaired statements. No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

- Formalizes the full active compiled LaTeX source of `arXiv:2207.12519v1` (`intro.tex`,
  `3PhaseBIM.tex`, `3PhaseAnalysis.tex`, `BalancedNk.tex`, `Conclusion.tex`, up to
  `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
  zero `sorry`s. All declarations live inside `namespace Papers.arxiv_2207_12519`.
- Covers conversion matrices $\Gamma, \Gamma^{\sf T}$ and Fortescue pseudoinverses (Lemma 1),
  internal/external $Y$ and $\Delta$ device models and three-phase line/network admittance
  equations (Sections 2.2–2.5), general six-bus-type three-phase analysis (Section 3, Remark 5),
  and balanced network Kronecker reduction, positive/zero-sequence per-phase equivalence
  (Lemma 4, Theorems 2 and 3), and Steps 2–3 recovery (Section 4).
- Documents six compiled-TeX statement discrepancies in `## Formalization Notes` with compiling
  standing-assumption-compliant counterexamples and sharp amended theorems, together with
  non-vacuity witnesses for both general unbalanced three-phase networks and six-bus mixed
  $Y/\Delta$ balanced networks.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (`intro.tex`) & Section 2.1 (`3PhaseBIM.tex`) | Sequence vectors $(\mathbf{1}, \alpha_+, \alpha_-)$, $\Gamma, \Gamma^{\sf T}$, normality, unitary $F$, pseudoinverses $\Gamma^\dag, \Gamma^{{\sf T}\dag}$, Lemma 1 (`thm:InverseG`), Remark 4 polar identities | [`ConversionMatrix.lean`](Papers/arxiv_2207_12519/ConversionMatrix.lean) |
| Sections 2.2–2.5 (`3PhaseBIM.tex`) | Internal models, $Y/\Delta$ conversion rules, Remarks 1–2, Eq. (4d)–(4e), Tables II–III external models, Remark 4 ($\Delta$–$Y$ equivalence), three-phase $\Pi$-model lines, `admittanceMatrix` $Y$, $I = Y V$, $S_{jk}$ | [`DevicesAndLines.lean`](Papers/arxiv_2207_12519/DevicesAndLines.lean) |
| Section 3 (`3PhaseAnalysis.tex`) | Six-way partition (`BusKind`), Table IV specifications, block-partitioned `I = Y V`, Steps 1–3 recovery and consistency, Remark 5 (`remark:DeviceSpec`), 3-bus unbalanced witness | [`ThreePhaseAnalysis.lean`](Papers/arxiv_2207_12519/ThreePhaseAnalysis.lean) |
| Section 4.1 (`BalancedNk.tex`) | Kronecker vector algebra, Table V balanced devices (`BalancedDeviceSpec`), balanced lines, $Y = Y^{1\phi} \otimes \mathbb{I}$, assumptions C1–C2, `BalancedAnalysisProblem` | [`BalancedNetwork.lean`](Papers/arxiv_2207_12519/BalancedNetwork.lean) |
| Section 4.2 (`BalancedNk.tex`) | Submatrices $A_{11}, A_{21}, A_{22}, A_{22}', A_{22}^0, Y_{-c}^{1\phi}$, symmetry, unique positive-sequence and zero-sequence per-phase network solutions | [`PerPhaseNetwork.lean`](Papers/arxiv_2207_12519/PerPhaseNetwork.lean) |
| Sections 4.3–4.5 (`BalancedNk.tex`) & Section 5 (`Conclusion.tex`) | Zero-sequence extraction, residual equation, Lemma 4 (`lemma:balanced.1`), Theorem 2 (`thm:1phiNk.C1C2`), Theorem 3 (`thm:1phiNk`), Steps 2–3 balanced recovery | [`PerPhaseAnalysis.lean`](Papers/arxiv_2207_12519/PerPhaseAnalysis.lean) |
| Section 4 counterexamples & witnesses | Standing-assumption-compliant counterexamples for Section 4 discrepancies and 6-bus all-device-type intended-domain witness | [`BalancedExamples.lean`](Papers/arxiv_2207_12519/BalancedExamples.lean) |
| Top-level umbrella | Re-exports all seven formalization modules | [`Papers/arxiv_2207_12519.lean`](Papers/arxiv_2207_12519/) |

## Verification

- Target: `Papers.arxiv_2207_12519`
- Build: `lake build`
- Axioms: `lake exe axioms --module Papers.arxiv_2207_12519` (uses only standard Lean axioms
  `propext`, `Classical.choice`, `Quot.sound`)
- Linters: `lake exe runLinter --no-build`
