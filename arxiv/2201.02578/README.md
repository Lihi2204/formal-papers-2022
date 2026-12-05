# Formalization of `arXiv:2201.02578v1`

Lean 4 formalization of Arindam Mitra, *"Quantifying unsharpness of observables in an
outcome-independent way"* (`arXiv:2201.02578v1`, `unsharpness_of-observables_v3.tex`;
Int J Theor Phys 61, 236 (2022)). Every compiled definition, lemma, proposition, theorem, corollary,
example, remark, tomography identity, and resource-theory result in `arXiv:2201.02578v1` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
Conjecture 1 (, `unsharpness_of-observables_v3.tex:793-795`) is resolved in full
in both directions: its first ($\mathcal{E}$ / $\Sigma_1 \ge \Sigma_2$) half is formally refuted via
an explicit $4$-outcome qubit POVM counterexample, whereas its second
($\mathcal{E}'$ / $\Sigma'_1 \ge \Sigma'_2$) half and its $\mathcal{E}'$ white-noise antitonicity
property are proved unconditionally for all finite-outcome qubit POVMs (see
`## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *Quantifying unsharpness of observables in an outcome-independent way*
- **Author(s)**: Arindam Mitra
- **Copyright**: Copyright © 2022 Arindam Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02578 (`arXiv:2201.02578v1`); DOI: https://doi.org/10.1007/s10773-022-05219-2; Int J Theor Phys 61, 236 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All sound definitions, lemmas (Lemmas 1–4), propositions (Propositions 1–2), theorems (Theorems 1–4),
corollaries (Corollaries 1–2), examples (Examples 1–2), remarks (Remarks 1–2), tomography
identities, and resource-theory results in `arXiv:2201.02578v1` are formalized in
`namespace Papers.arxiv_2201_02578` **solely under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems. All reusable
finite-dimensional POVM and quantum-instrument prerequisites reside in
`PaperLib.LinearAlgebra.QuantumInformation.POVM` and
`PaperLib.LinearAlgebra.QuantumInformation.QuantumInstrument` (with matrix trace-norm support from
`PaperLib.LinearAlgebra.TraceNorm.DaySo`).

Conjecture 1 (, `unsharpness_of-observables_v3.tex:793-795`) is resolved in full:
its first half (monotonicity of $\mathcal{E}$ / $\Sigma_1 \ge \Sigma_2$ for general qubit
observables) is formally refuted via an explicit $4$-outcome nonzero-effect qubit POVM
counterexample (`Papers.arxiv_2201_02578.not_conjecture1_sigma` and
`Papers.arxiv_2201_02578.not_conjecture1_unsharpness`), whereas its second half (monotonicity of
$\mathcal{E}'$ / $\Sigma'_1 \ge \Sigma'_2$) and its $\mathcal{E}'$ white-noise antitonicity
property hold unconditionally for all finite-outcome qubit POVMs and are proved in
`Papers.arxiv_2201_02578.qubit_sigmaPrime2_le_sigmaPrime1`,
`Papers.arxiv_2201_02578.qubit_unsharpnessAvg_le_whiteNoisePOVM`, and
`Papers.arxiv_2201_02578.qubit_unsharpnessAvg_whiteNoisePOVM_antitone`. Two minor statement
discrepancies in Remark 2 (zero-effect boundary case in dimension $d \ge 3$) and Section 5 Eq. (36)
(missing factor of $2$) are documented with sharp repairs and counterexamples under
`## Formalization Notes`.

## Refuted Key Results

- **Conjecture 1 (, `unsharpness_of-observables_v3.tex:793-795`, `arXiv:2201.02578v1`) — $\mathcal{E}$ / $\Sigma_1 \ge \Sigma_2$ assertion**:
  The first assertion of Conjecture 1 (, claiming via Theorem 3 that every
  finite-outcome qubit observable $\mathcal{A}$ with $\dim \mathcal{H} = 2$ satisfies
  $\Sigma_1^{\mathcal{A}} \ge \Sigma_2^{\mathcal{A}}$ and
  $\mathcal{E}(\mathcal{A}) \le \mathcal{E}(\mathcal{A}^\lambda)$ for all $\lambda \in [0, 1]$) is
  refuted beyond dichotomic POVMs under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) by `Papers.arxiv_2201_02578.not_conjecture1_sigma` and
  `Papers.arxiv_2201_02578.not_conjecture1_unsharpness` (via the $4$-outcome nonzero-effect qubit
  POVM `Papers.arxiv_2201_02578.conjecture1Counterexample` at $\lambda = 3/4$, paired with joint
  non-vacuity witness `Papers.arxiv_2201_02578.conjecture1_hypotheses_nonempty`), whereas its
  second assertion ($\Sigma'^{\mathcal{A}}_2 \le \Sigma'^{\mathcal{A}}_1$ and
  $\mathcal{E}'(\mathcal{A}) \le \mathcal{E}'(\mathcal{A}^\lambda)$ for all $\lambda \in [0, 1]$,
  via Theorem 4) holds unconditionally for all finite-outcome qubit POVMs and is proved in
  `Papers.arxiv_2201_02578.qubit_sigmaPrime2_le_sigmaPrime1` and
  `Papers.arxiv_2201_02578.qubit_unsharpnessAvg_le_whiteNoisePOVM`.
- **Downstream results not formalized (depend on refuted Conjecture 1, )**:
  The unnumbered Section 4.2 white-noise antitonicity corollary for $\mathcal{E}$
  (`unsharpness_of-observables_v3.tex:797`, claiming
  $\mathcal{E}(\mathcal{A}^{\lambda_2}) \ge \mathcal{E}(\mathcal{A}^{\lambda_1})$ for all
  $0 \le \lambda_2 \le \lambda_1 \le 1$ and all qubit observables $\mathcal{A}$) is refuted at
  $\lambda_1 = 1$, $\lambda_2 = 3/4$ by `Papers.arxiv_2201_02578.not_conjecture1_unsharpness` and
  omitted, whereas its valid $\mathcal{E}'$ counterpart holds unconditionally for all finite-outcome
  qubit POVMs and is formalized as
  `Papers.arxiv_2201_02578.qubit_unsharpnessAvg_whiteNoisePOVM_antitone`.

## Formalization Notes

All notes below pertain strictly to compiled source text in
`unsharpness_of-observables_v3.tex` (`arXiv:2201.02578v1`,
*Quantifying unsharpness of observables in an outcome-independent way* by Arindam Mitra).

1. **Conjecture 1 (, `unsharpness_of-observables_v3.tex:793-795`, `arXiv:2201.02578v1`) — Partial refutation ($\mathcal{E}$ half refuted, $\mathcal{E}'$ half proved):**
   - *Compiled source statement*: Conjecture 1 conjectures that for every qubit observable
     $\mathcal{A}$ ($\dim \mathcal{H} = 2$), both $\Sigma_1^{\mathcal{A}} \ge \Sigma_2^{\mathcal{A}}$
     (equivalently $\mathcal{E}(\mathcal{A}^\lambda) \ge \mathcal{E}(\mathcal{A})$ for all
     $\lambda \in [0, 1]$) and $\Sigma'^{\mathcal{A}}_1 \ge \Sigma'^{\mathcal{A}}_2$
     (equivalently $\mathcal{E}'(\mathcal{A}^\lambda) \ge \mathcal{E}'(\mathcal{A})$ for all
     $\lambda \in [0, 1]$) hold.
   - *Resolution*:
     - The first ($\mathcal{E}$ / $\Sigma_1 \ge \Sigma_2$) assertion does not hold beyond
       dichotomic qubit POVMs. For the $4$-outcome nonzero-effect qubit POVM
       `Papers.arxiv_2201_02578.conjecture1Counterexample`
       ($A_0 = \mathrm{diag}(1, 0)$, $A_1 = A_2 = A_3 = \frac{1}{3}\mathrm{diag}(0, 1)$ on
       $\mathbb{C}^2$), direct calculation yields $\mathcal{X}^{\mathcal{A}} = \mathrm{diag}(1, 1/3)$,
       $\Sigma_1^{\mathcal{A}} = \frac{1}{12} < \frac{1}{6} = \Sigma_2^{\mathcal{A}}$, and
       $\mathcal{E}(\mathcal{A}^{3/4}) = \frac{21}{32} < \frac{2}{3} = \mathcal{E}(\mathcal{A})$.
       This refutation is proved under standard Lean axioms (`propext`, `Classical.choice`,
       `Quot.sound`) in `Papers.arxiv_2201_02578.not_conjecture1_sigma` and
       `Papers.arxiv_2201_02578.not_conjecture1_unsharpness` (which likewise refutes the
       $\mathcal{E}$ white-noise antitonicity property discussed in the prose remark at
       `unsharpness_of-observables_v3.tex:797` upon specializing to $\lambda_1 = 1, \lambda_2 = 3/4$),
       paired with the joint non-vacuity witness
       `Papers.arxiv_2201_02578.conjecture1_hypotheses_nonempty` and verified values
       `Papers.arxiv_2201_02578.sigma1_conjecture1Counterexample`,
       `Papers.arxiv_2201_02578.sigma2_conjecture1Counterexample`,
       `Papers.arxiv_2201_02578.unsharpness_conjecture1Counterexample`, and
       `Papers.arxiv_2201_02578.unsharpness_whiteNoisePOVM_conjecture1Counterexample`.
     - The second ($\mathcal{E}'$ / $\Sigma'_1 \ge \Sigma'_2$) assertion and its $\mathcal{E}'$
       white-noise antitonicity analog of Corollary 2 (discussed at
       `unsharpness_of-observables_v3.tex:797`) hold unconditionally for every finite-outcome qubit
       POVM and are proved under standard Lean axioms in
       `Papers.arxiv_2201_02578.qubit_sigmaPrime2_le_sigmaPrime1`,
       `Papers.arxiv_2201_02578.qubit_unsharpnessAvg_le_whiteNoisePOVM`, and
       `Papers.arxiv_2201_02578.qubit_unsharpnessAvg_whiteNoisePOVM_antitone`.

2. **Remark 2 (, `unsharpness_of-observables_v3.tex:530-533`, `arXiv:2201.02578v1`) — Implicit nonzero-effect hypothesis:**
   - *Compiled source statement*: Remark 2 states that $\mathcal{E}(\mathcal{A}) = 0$ only if
     $\|A_i\| = 1$ for all $i \in \Omega_{\mathcal{A}}$, and hence that $\mathcal{E}(\mathcal{A}) = 0$
     with $n_{\mathcal{A}} \ge d$ implies $\mathcal{A}$ is a PVM. Line 533 also writes
     "$n \le d$" when introducing the non-faithful regime.
   - *Discrepancy & repair*: When zero effects ($A_i = 0$) are permitted in dimension $d \ge 3$,
     adjoining $0$ effects increases $n_{\mathcal{A}}$ without altering $\mathcal{X}^{\mathcal{A}}$.
     For `Papers.arxiv_2201_02578.exRemark2QutritZero` on $\mathbb{C}^3$
     ($A_0 = \mathrm{diag}(1, \frac{1}{2}, 0)$, $A_1 = \mathrm{diag}(0, \frac{1}{2}, 1)$,
     $A_2 = 0$), we have $n_{\mathcal{A}} = d = 3$ and
     $\mathcal{E}(\mathcal{A}) = \mathcal{E}'(\mathcal{A}) = 0$
     (`Papers.arxiv_2201_02578.unsharpness_exRemark2QutritZero`,
     `Papers.arxiv_2201_02578.unsharpnessAvg_exRemark2QutritZero`), yet $\mathcal{A}$ is not
     sharp (`Papers.arxiv_2201_02578.not_isSharpPOVM_exRemark2QutritZero`). Adding the implicit
     nonzero-effect condition ($\forall i, A_i \ne 0$) restores faithfulness for
     $n_{\mathcal{A}} \ge d$ (`Papers.arxiv_2201_02578.isSharpPOVM_of_unsharpness_eq_zero_of_finrank_le_card`,
     `Papers.arxiv_2201_02578.isSharpPOVM_of_unsharpnessAvg_eq_zero_of_finrank_le_card`). In the
     qubit case ($d = 2$), faithfulness holds unconditionally without any nonzero-effect or
     outcome-count assumption (`Papers.arxiv_2201_02578.unsharpness_eq_zero_iff_isSharpPOVM_fin_two`,
     `Papers.arxiv_2201_02578.unsharpnessAvg_eq_zero_iff_isSharpPOVM_fin_two`).

3. **Section 5 tomography reconstruction (, `unsharpness_of-observables_v3.tex:804,814-815`, `arXiv:2201.02578v1`) — Factor-of-$2$ discrepancy in Eq. (36) and matrix-entry label:**
   - *Compiled source statement*: Line 804 displays the $(2,2)$ entry of the qubit $E$-matrix as
     $d$ rather than $b$ (lines 810–817 write $b$). At lines 814–815 (Eq. (36)), the source prints
     $c \approx (\frac{f_{x,+}}{2n_{x,+}} - \frac{f_{z,+}}{4n_{z,+}} - \frac{f_{z,-}}{4n_{z,-}})
     + i(\frac{f_{y,+}}{2n_{y,+}} - \frac{f_{z,+}}{4n_{z,+}} - \frac{f_{z,-}}{4n_{z,-}})$.
   - *Discrepancy & repair*: From Eq. (34) at line 810,
     $\mathcal{P}^L(|\pm, x\rangle\langle\pm, x|; \mathcal{A}) = \frac{a + b \pm 2\,\mathrm{Re}(c)}{2}$
     and $\mathcal{P}^L(|\pm, y\rangle\langle\pm, y|; \mathcal{A}) = \frac{a + b \pm 2\,\mathrm{Im}(c)}{2}$,
     the exact asymptotic inversion has coefficients $1$ and $1/2$ rather than $1/2$ and $1/4$:
     $c = (p_{x,+} - \frac{p_{z,+} + p_{z,-}}{2}) + i(p_{y,+} - \frac{p_{z,+} + p_{z,-}}{2})$.
     The displayed Eq. (36) expression evaluates to $\frac{1}{2} c$ instead of $c$. Both the exact
     reconstruction and the factor-of-$2$ discrepancy with separating witness are formalized in
     `Papers.arxiv_2201_02578.eMatrix_offDiag_eq_reconstruct`,
     `Papers.arxiv_2201_02578.eMatrix_offDiag_half_eq_paper_eq36`, and
     `Papers.arxiv_2201_02578.exists_qubit_POVM_paper_eq36_ne_offDiag`.

4. **Minor source typographical slips (repaired transparently in Lean statements):**
   - `unsharpness_of-observables_v3.tex:153` writes $A_j < A_j^2$ instead of $A_j^2 < A_j$
     (proved as $A_j^2 < A_j$ in Section 2.1 and `LudersMeasures.lean`).
   - `unsharpness_of-observables_v3.tex:170,173` write $\langle e'_{\max}|E^{\mathcal{A}}|e'_{\max}\rangle$
     where the surrounding calculation uses $\langle e'_{\max}|(\mathbb{I} - E^{\mathcal{A}})|e'_{\max}\rangle = \|\mathbb{I} - E^{\mathcal{A}}\|$;
     `unsharpness_of-observables_v3.tex:191` writes $E_i$ for $A_i$;
     `unsharpness_of-observables_v3.tex:315` writes $\le$ instead of $=$ before the triangle inequality $\le$;
     `unsharpness_of-observables_v3.tex:753` writes $\mathcal{E}(\mathcal{A})$ in place of $\mathcal{E}'(\mathcal{A})$
     and `unsharpness_of-observables_v3.tex:769` writes $\Sigma^{\mathcal{W}}_1 \ge \Sigma^{\mathcal{W}}_2$
     in Proposition 2 in place of $\Sigma'^{\mathcal{W}}_1 \ge \Sigma'^{\mathcal{W}}_2$.

## Module Map

| File | Contents & Paper Correspondence |
| :--- | :--- |
| [Papers/arxiv_2201_02578.lean](Papers/arxiv_2201_02578/) | Paper umbrella exporting all four modules |
| [Defs.lean](Papers/arxiv_2201_02578/Defs.lean) | Core definitions ($E^{\mathcal{A}}$, $\mathcal{E}^L$, $\mathcal{E}'^L$, $\mathcal{X}^{\mathcal{A}}$, $\mathcal{E}$, $\mathcal{E}'$, $\mathcal{A}^\lambda$, $\Sigma/\Sigma'$, Liu–Luo uncertainty $F_\rho(\mathcal{A})$, `diagOp`) |
| [LudersMeasures.lean](Papers/arxiv_2201_02578/LudersMeasures.lean) | Sections 3.1–3.2: conditional repeatability, faithfulness, Lemmas 1–2, Remark 1, Examples 1–2, Theorems 1–2, Corollaries 1–2 |
| [UncertaintyAndTomography.lean](Papers/arxiv_2201_02578/UncertaintyAndTomography.lean) | Sections 2.4, 3.3, 5, 6: Liu–Luo uncertainty correspondence, qubit tomography & Eq. (36) correction, depolarizing channel & state discrimination |
| [InstrumentIndependent.lean](Papers/arxiv_2201_02578/InstrumentIndependent.lean) | Sections 4.1–4.2: optimal compatible instrument, Remark 2 analysis, Lemmas 3–4, Theorems 3–4, Propositions 1–2, Conjecture 1 disproof ($\mathcal{E}$) and proof ($\mathcal{E}'$) |
| [formalization.yaml](formalization.yaml) | Machine-readable formalization metadata (`v0.4`) |
