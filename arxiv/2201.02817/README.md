# Generating Solutions of a Linear Equation and Structure of Elements of the Zelisko Group II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **V. A. Bovdi and V. P. Shchedryk**, *"Generating solutions of a linear equation and structure of elements of the Zelisko group II"*, `arXiv:2201.02817v1` (2022).

## Source & Attribution

- **Title**: *Generating solutions of a linear equation and structure of elements of the Zelisko group II*
- **Author(s)**: V. A. Bovdi, V. P. Shchedryk
- **Copyright**: Copyright © 2022 V. A. Bovdi, V. P. Shchedryk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02817 (`arXiv:2201.02817v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, corollary, and theorem of `arXiv:2201.02817v1` (including all five block cases `(i)–(v)` of Theorem 1) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or conditional conjecture hypotheses. Minor statement/typographical discrepancies in the preprint (such as the missing unit inverse in $\overline{\alpha}_i$ before Lemma 2 and the quotient-ring subscript in Theorem 1(v)) are documented with counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Mathematical Overview & Module Structure

Let $R$ be a commutative Bézout domain (`[CommRing R] [IsDomain R] [IsBezout R]`) of almost stable range one (`[Ring.HasAlmostStableRangeOne R]`, also called stable range $1.5$), and let $R_m = R / (m)$ (`R ⧸ Ideal.span {m}`) for nonzero $m \in R$. For a diagonal matrix $\Phi = \mathrm{diag}(1, \ldots, 1, \varphi_t, \ldots, \varphi_k, 0, \ldots, 0) \in R_m^{n \times n}$ with $\varphi_t \mid \varphi_{t+1} \mid \cdots \mid \varphi_k$, the **Zelisko group** is the subgroup
$$\mathbf{G}_\Phi = \{ H \in \mathrm{GL}_n(R_m) \mid \exists S \in \mathrm{GL}_n(R_m),\ H \Phi = \Phi S \} \le \mathrm{GL}_n(R_m).$$

### Supporting `PaperLib` Theory

- `PaperLib/RingTheory/UnimodularRow/AlmostStableRangeExt.lean`: defines `Ring.HasAlmostStableRangeOne`, proves its equivalence with `Ring.HasStableRangeOne (R ⧸ Ideal.span {c})` for all $c \neq 0$, establishes that every principal ideal domain has almost stable range one (`Ring.HasAlmostStableRangeOne.of_isPrincipalIdealRing_isDomain`) while $\mathbb{Z}[X]$ does not, proves mutual-divisibility association under stable range one, and develops unit-GCD factorizations and principal annihilators in quotients of Bézout domains (`IsBezout.exists_isUnit_quotient_gcd_mul`, `IsBezout.annihilator_mk_span_singleton_of_span_eq`).

### Paper Modules (`namespace Papers.arxiv_2201_02817`)

- [`Defs.lean`](Papers/arxiv_2201_02817/Defs.lean) (Section 1):
  - `zeliskoGroup`: the subgroup $\mathbf{G}_\Phi \le \mathrm{GL}_n(R)$.
  - `IsGeneratingSolution`: generating solutions of $a y = b$, existence (`exists_isGeneratingSolution`), and uniqueness up to association (`associated_of_isGeneratingSolution`) in $R / (m)$.
  - `exists_eq_gcd_mul_isUnit_quotient`, `eq1_isGeneratingSolution`, `annihilator_ideal_of_eq_gcd_mul_isUnit`: Eq. (1) factorizations and explicit generating solutions.
  - `example1_rep1`, `example1_annihilator_and_solutions`, `example1_rep2`, `example1_quotient_int`: Example 1 in $\mathbb{Z}_{36}$.
- [`GeneratingSolutions.lean`](Papers/arxiv_2201_02817/GeneratingSolutions.lean) (Section 2, first half):
  - `lemma1_isGeneratingSolution_mul`: Lemma 1 (product of generating solutions along $\overline{c}_1 \mid \overline{c}_2 \mid \overline{c}_3$).
  - `isGeneratingSolution_telescopingWeight`: Eq. (2) chain generating solutions.
  - `lemma2_eq1_isGeneratingSolution_annihilator`, `corollary1_eq1_mul_annihilator`, `exists_coherent_annihilators_of_chain`: repaired Lemma 2 and Corollary 1 for coherent annihilator generators (paired with `counterexample_lemma2_corollary1_uninverted_unit`).
  - `example2_zmod144`, `example2_zmod144_annihilator8_and_solutions18`: Example 2 in $\mathbb{Z}_{144}$.
- [`DeterminantSymmetry.lean`](Papers/arxiv_2201_02817/DeterminantSymmetry.lean) (Section 2, second half):
  - `telescopingWeight`, `prod_telescopingWeight_eq_prod_telescopingWeight_inv`: combinatorial permutation invariance of telescoping subdiagonal products over any commutative ring.
  - `lemma3_detTerm_eq_inv`, `lemma3_detTerm_eq_transpose`: Lemma 3 ($\gamma_\sigma = \gamma_{\sigma^{-1}} = \delta_\sigma$).
  - `lemma4_detTerm_eq`, `lemma4_det_eq`, `lemma4_isUnit_iff`: Lemma 4 (termwise and determinant equality of lower- vs. upper-weighted matrices).
- [`ZeliskoGroup.lean`](Papers/arxiv_2201_02817/ZeliskoGroup.lean) (Section 3, master characterization):
  - `zeliskoDiag`, `zeliskoUnitZeroDiag`, `zeliskoFormMatrix`: diagonal and block-structured matrix carriers.
  - `mem_zeliskoGroup_zeliskoDiag_iff`, `mem_zeliskoGroup_zeliskoDiag_entrywise_iff`: complete $(\Rightarrow)$ and $(\Leftarrow)$ characterization of $\mathbf{G}_\Phi$ over $R / (m)$.
  - `exists_zeliskoChainData`: existence of step generating solutions and annihilator generators for any divisibility chain.
  - `mem_zeliskoGroup_fromBlocks_one_zero_iff`: general-ring block characterization for $\mathrm{diag}(1, \ldots, 1, 0, \ldots, 0)$.
- [`ZeliskoBlocks.lean`](Papers/arxiv_2201_02817/ZeliskoBlocks.lean) (Section 3, explicit block decompositions & witnesses):
  - `theorem1_case_i`, `theorem1_case_ii`, `theorem1_case_iii`, `theorem1_case_iv`, `theorem1_case_v`: explicit block-matrix characterizations for all five cases `(i)–(v)` of Theorem 1 on `Matrix.GeneralLinearGroup (Fin n) (R ⧸ Ideal.span {m})`.
  - `nonvacuous_theorem1_case_i_int_mod12`: concrete $4 \times 4$ Case (i) witness over $\mathbb{Z} / 12\mathbb{Z}$ with nonzero off-diagonal entries across $H_{21}$, $H_{22}$, and $H_{32}$.

## Formalization Notes

Source: V. A. Bovdi and V. P. Shchedryk, *"Generating solutions of a linear equation and structure of elements of the Zelisko group II"*, `arXiv:2201.02817v1` (`main.tex`).

During formalization, four minor statement/typographical discrepancies in compiled `main.tex` were identified, verified with counterexamples on canonical carriers satisfying the paper's standing assumptions, and repaired cleanly in Lean:

1. **Unit-factor inversion in $\overline{\alpha}_i$ for Lemma 2 and Corollary 1 (`main.tex`, lines 215, 222–229, 267–272)**
   - *Source text*: For $\overline{c}_i = \overline{\mu_{c_i}} \overline{e}_i$ with $\mu_{c_i} = (c_i, m)$, $\overline{e}_i \in U(R_m)$, and $\alpha_{c_i} = m / \mu_{c_i}$ (Eq. (3)), line 215 defines $\overline{\alpha}_i := \overline{\alpha}_{c_i} \overline{e}_i$, after which Lemma 2 and Corollary 1 state that $\widetilde{\overline{c}_2 / \overline{c}_1}$ is a generating solution of $\overline{\alpha}_2 \overline{x} = \overline{\alpha}_1$ satisfying $(\widetilde{\overline{c}_2 / \overline{c}_1}) \overline{\alpha}_2 = \overline{\alpha}_1$. In the proof of Lemma 2 (line 245), the authors solve $\overline{\alpha}_2 \overline{\sigma} = \overline{\alpha}_1$ using $\sigma = (\mu_{c_2} / \mu_{c_1}) e_1 e_2^{-1}$, whereas the generating solution $\widetilde{\overline{c}_2 / \overline{c}_1}$ of $\overline{c}_1 \overline{x} = \overline{c}_2$ from Lemma 1 (line 150) carries the inverted unit ratio $\overline{(\mu_{c_2} / \mu_{c_1})} \overline{e}_2 (\overline{e}_1)^{-1}$.
   - *Counterexample*: Over $R = \mathbb{Z}$ with $m = 25 \notin \{0, U(\mathbb{Z})\}$ and $\overline{c}_1 = \overline{5}$, $\overline{c}_2 = \overline{10}$ in $\mathbb{Z} / (25)$ ($\overline{c}_1 \mid \overline{c}_2$, $\mu_{c_1} = \mu_{c_2} = 5$, $\alpha_{c_1} = \alpha_{c_2} = 5$), every valid Eq. (1) unit pair $\overline{e}_1, \overline{e}_2 \in (\mathbb{Z} / (25))^\times$ yields $\overline{\alpha}_1 = \overline{5} \overline{e}_1 = \overline{5}$ and $\overline{\alpha}_2 = \overline{5} \overline{e}_2 = \overline{10}$, while every generating solution $\overline{\gamma}$ of $\overline{5} \overline{x} = \overline{10}$ satisfies $\gamma \equiv 2 \pmod{5}$ and hence $\overline{\alpha}_2 \overline{\gamma} = \overline{20} \neq \overline{5} = \overline{\alpha}_1$ (`Papers.arxiv_2201_02817.counterexample_lemma2_corollary1_uninverted_unit`).
   - *Repair*: Defining $\overline{\alpha}_i := \overline{\alpha}_{c_i} (\overline{e}_i)^{-1}$ (coherent with the Eq. (1) unit factors of $\widetilde{\overline{c}_2 / \overline{c}_1}$ while preserving $\langle \overline{\alpha}_i \rangle = \mathrm{Ann}(\overline{c}_i)$) makes both Lemma 2 and Corollary 1 hold in full generality (`lemma2_eq1_isGeneratingSolution_annihilator`, `corollary1_eq1_mul_annihilator`, `exists_coherent_annihilators_of_chain`). Note that Theorem 1 (`mem_zeliskoGroup_zeliskoDiag_iff`) holds for *any* generators $\alpha_j$ of $\mathrm{Ann}(\varphi_j)$.

2. **Coset enumeration in Example 2 (`main.tex`, lines 297–298)**
   - *Source text*: In $R_m = \mathbb{Z}_{144}$, lines 297–298 write $\mathrm{Ann}(\overline{4}) = \{\overline{0}, \overline{36}, \overline{72}\} = \overline{36}\mathbb{Z}_{144}$ and $\overline{2} + \mathrm{Ann}(\overline{4}) = \{\overline{2}, \overline{38}, \overline{74}\}$.
   - *Counterexample*: In $\mathbb{Z}_{144}$, $\overline{4} \cdot \overline{108} = \overline{0}$ with $\overline{108} \notin \{\overline{0}, \overline{36}, \overline{72}\}$, and $\overline{4} \cdot \overline{110} = \overline{8}$ with $\overline{110} \notin \{\overline{2}, \overline{38}, \overline{74}\}$ (`counterexample_example2_annihilator_omission`).
   - *Repair*: Both 4-element sets $\mathrm{Ann}(\overline{4}) = \{\overline{0}, \overline{36}, \overline{72}, \overline{108}\}$ and $\overline{2} + \mathrm{Ann}(\overline{4}) = \{\overline{2}, \overline{38}, \overline{74}, \overline{110}\}$ (together with all remaining assertions of Example 2) are proved in `example2_zmod144` and `example2_zmod144_annihilator8_and_solutions18`.

3. **Displayed $(2, 1)$ entry in Lemma 4 (`main.tex`, lines 379 and 386 vs. lines 401 and 403)**
   - *Source text*: In the displayed matrices $A$ and $B$ of Lemma 4 (, lines 379 and 386), the $(2, 1)$ entry is typeset with $h_{11}$ ($a_{21} h_{11}$ in $A$ and $h_{11}$ in $B$), whereas the general Leibniz-term formulas in the proof (lines 401 and 403) and the application in Theorem 1 (line 606) use the $(2, 1)$ entry $h_{21}$ ($a_{21} h_{21}$ in $A$ and $h_{21}$ in $B$).
   - *Counterexample & repair*: `erratum_lemma4_proof_entry_mismatch` exhibits $2 \times 2$ integer matrices where the printed $(2, 1)$ entry differs from the proof formula and alters the determinant; `leftWeightedMatrix`, `rightWeightedMatrix`, `lemma4_detTerm_eq`, and `lemma4_det_eq` formalize the general $(i, j)$ entry formula from the proof.

4. **Quotient ring in Theorem 1(v) (`main.tex`, line 469)**
   - *Source text*: For $\Phi = \mathrm{diag}(1, \ldots, 1, 0, \ldots, 0) \in R_m^{n \times n}$, Theorem 1(v) writes $M_{11} \in \mathrm{GL}_s(R)$ and $M_{22} \in \mathrm{GL}_{n-s}(R)$ rather than $\mathrm{GL}_s(R_m)$ and $\mathrm{GL}_{n-s}(R_m)$.
   - *Counterexample & repair*: Over $R = \mathbb{Z}$, $m = 5$, $n = 2$, $s = 1$, $\mathrm{diag}(\overline{2}, \overline{1}) \in \mathbf{G}_{\mathrm{diag}(\overline{1}, \overline{0})} \le \mathrm{GL}_2(\mathbb{Z} / (5))$ has top-left block $(\overline{2}) \in \mathrm{GL}_1(\mathbb{Z} / (5))$ outside the image of $\mathrm{GL}_1(\mathbb{Z})$ (`counterexample_theorem1_case_v_base_ring_units`). The characterization over $R_m$ (and more generally any commutative ring) is proved in `mem_zeliskoGroup_fromBlocks_one_zero_iff` and `theorem1_case_v`.
