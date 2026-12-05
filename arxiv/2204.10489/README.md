# Generalized Weighted Composition Operators on Weighted Hardy Spaces (`arXiv:2204.10489v1`)

This directory contains a Lean 4 formalization of Lian Hu, Songxiao Li, and Rong Yang, *"Generalized weighted composition operators on weighted Hardy spaces"* (`arXiv:2204.10489v1`, 2022-04-22), verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

**Important note on refuted claim:** Theorem 1's converse necessity claim (`main.tex:174`, proof lines `268–296`, claiming $D_{m,\psi,\varphi}$ with symbols given by Eq. (1)–Eq. (2) is $J_w$-symmetric only if $a_0 = 0$ or $a_1 = 0$) is **false** and formally refuted in `Papers.arxiv_2204_10489.not_theorem1_converse_only_if` (witnessed by `Papers.arxiv_2204_10489.theorem1_converse_counterexample`). Lemma 1, Theorem 1's forward symbol characterization, Theorem 1's sufficiency Cases 1–3 ($a_0 = 0 \lor a_1 = 0$), and all downstream results (Theorems 2, 3, 4, and 5) depend only on the sound forward direction and are all formally proved.

## Source & Attribution

- **Title**: *Generalized weighted composition operators on weighted Hardy spaces*
- **Author(s)**: Lian Hu, Songxiao Li, Rong Yang
- **Copyright**: Copyright © 2022 Lian Hu, Songxiao Li, Rong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10489 (`arXiv:2204.10489v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1 converse necessity** (`main.tex:174`, proof `main.tex:268–296`, `arXiv:2204.10489v1`) — refuted by `Papers.arxiv_2204_10489.not_theorem1_converse_only_if` and witnessed by `Papers.arxiv_2204_10489.theorem1_converse_counterexample` (standard Lean axioms only; see [Formalization Notes](#formalization-notes)). Specifically, the claim that analytic symbols $\varphi, \psi$ satisfying Eq. (1)–Eq. (2) yield a $J_w$-symmetric operator $D_{m,\psi,\varphi}$ *only if* $a_0 = 0 \lor a_1 = 0$ fails on $H^2(1)$ ($w = 1$) for every $m \in \mathbb{N}$ at $a_0 = 1/4$, $a_1 = 1/16$, $a_2 = 1$, $\varphi(z) = (4 - z)^{-1}$, and $\psi(z) = (4^{m+1}/m!) z^m (4 - z)^{-(m+1)}$.

All downstream results (Theorems 2, 3, 4, and 5 in `main.tex`) depend only on the sound forward direction of Theorem 1 (`Papers.arxiv_2204_10489.theorem1_forward`) and are formally proved in full, alongside Theorem 1's sound Cases 1–3 sufficiency (`Papers.arxiv_2204_10489.theorem1_converse_of_eq_zero`).

## Scope and Canonical Carriers

- **Canonical carriers**: All results are formalized inside `namespace Papers.arxiv_2204_10489` using the shared reproducing-kernel Hilbert space `Complex.WeightedHardySpace (fun n ↦ β n ^ 2)` (`Complex.IsDiscWeight`, `Complex.IsDiscSelfMap`, `Complex.IsBiholomorphicOn`, `TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv`, `WeightedHardySpace.reproducingKernel`, `WeightedHardySpace.derivReproducingKernel`, `WeightedHardySpace.schwarzConj`, `WeightedHardySpace.rotationIso`, `WeightedHardySpace.hilbertBasis`), conjugation and complex-symmetry predicates (`InnerProductSpace.IsConjugation`, `ContinuousLinearMap.IsCSymmetric`), and Mathlib's `IsSelfAdjoint` / `IsStarNormal`.
- **Natural weight generality**: The paper's positive weight assumption (`IsPaperWeight β`: $\beta(n) > 0$, $\beta(0) = 1$, $1 \le \liminf \beta(n)^{1/n}$) implies `Complex.IsDiscWeight (fun n ↦ β n ^ 2)` via `Papers.arxiv_2204_10489.IsPaperWeight.isDiscWeight_sq`. Theorems 1–5 are proved for any weight sequence satisfying `[Complex.IsDiscWeight (fun n ↦ β n ^ 2)]`, automatically covering `IsPaperWeight β`.
- **Non-vacuity witnesses**: Joint satisfiability of standing and theorem hypotheses on $H^2(1)$ is verified in `Papers.arxiv_2204_10489.isPaperWeight_const_one`, `Papers.arxiv_2204_10489.theorem1_converse_counterexample`, `Papers.arxiv_2204_10489.theorem2_nonvacuity_witness`, and `Papers.arxiv_2204_10489.nonvacuity_witness_hardy_zero_proj`.

## Module Overview and Source Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| §1 Setup (`main.tex:95–133`) | `Defs.lean` | `IsPaperWeight`, `genSchwarzConj`, `IsBoundedGenWeightedComp`, `genWeightedCompOp`, `seriesP`, `seriesQ` | Proved |
| Lemma 1 (`main.tex:141–151`) | `Defs.lean` | `lemma1_adjoint_reproducingKernel`, `lemma1_adjoint_reproducingKernel_apply` | Proved |
| Theorem 1 forward (`main.tex:155–266`) | `Characterization.lean` | `isCSymmetric_genSchwarzConj_iff_kernelEq`, `theorem1_symbol_psi`, `theorem1_symbol_phi_mul_seriesP`, `theorem1_symbol_phi`, `theorem1_forward` | Proved |
| Theorem 1 converse Cases 1–3 (`main.tex:296–312`) | `Characterization.lean` | `theorem1_converse_of_eq_zero` | Proved |
| Theorem 1 converse necessity (`main.tex:174, 268–296`) | `Characterization.lean` | `theorem1_converse_counterexample`, `not_theorem1_converse_only_if` | Refuted |
| Theorem 2 (`main.tex:317–362`) | `Automorphisms.lean` | `theorem2_of_symbol_phi`, `theorem2_automorphism_classification`, `theorem2_nonvacuity_witness` | Proved |
| Theorem 3 (`main.tex:367–461`) | `HermitianNormal.lean` | `theorem3_isSelfAdjoint_iff`, `theorem3_isSelfAdjoint_iff_mem_range` | Proved |
| Theorem 4 (`main.tex:465–487`) | `HermitianNormal.lean` | `theorem4_isStarNormal_of_map_zero` | Proved |
| Theorem 5 (`main.tex:491–535`) | `HermitianNormal.lean` | `theorem5_isStarNormal_iff_of_deriv_zero` | Proved |

- Top-level export barrel: [Papers/arxiv_2204_10489.lean](Papers/arxiv_2204_10489/)
- Errata and proof notes: [Formalization Notes](#formalization-notes)

## Formalization Notes

### Formalization Errata and Proof Notes (`arXiv:2204.10489v1`)

This note records statement discrepancies and proof gaps observed while formalizing Lian Hu, Songxiao Li, and Rong Yang, *"Generalized weighted composition operators on weighted Hardy spaces"* (`main.tex`, `arXiv:2204.10489v1`).

### 1. Theorem 1 Converse Necessity Claim (`main.tex:174`, `268–296`) — Refuted

- **Compiled location**: Theorem 1, `main.tex:174` and proof `main.tex:268–296` (`arXiv:2204.10489v1`).
- **Source statement**: For $a_0, a_1 \in \mathbb{D}$ and $a_2 \in \mathbb{C}$, if $\varphi$ and $\psi$ are analytic maps on $\mathbb{D}$ defined by Eq. (1) and Eq. (2), then $D_{m,\psi,\varphi}$ is $J_w$-symmetric on $H^2(\beta)$ *only if* $a_0 = 0$ or $a_1 = 0$ (or both are $0$).
- **Discrepancy**: The necessity condition $a_0 = 0 \lor a_1 = 0$ does not hold in general under the standing and Theorem 1 hypotheses. In particular, on the classical Hardy space $H^2(1)$ ($\beta(n) = 1$ for all $n \in \mathbb{N}$) with $w = 1$, for every $m \in \mathbb{N}$ the choices
  $$a_0 = \frac{1}{4}, \qquad a_1 = \frac{1}{16}, \qquad a_2 = 1, \qquad \varphi(z) = \frac{1}{4 - z}, \qquad \psi(z) = \frac{4^{m+1}}{m!} \frac{z^m}{(4 - z)^{m+1}}$$
  satisfy `IsPaperWeight β`, `IsDiscSelfMap φ`, holomorphicity and nontriviality of $\psi$ on $\mathbb{D}$, boundedness of $D_{m,\psi,\varphi}$ on $H^2(1)$, non-vanishing $p(z) = m!\, 4^{m+1} (4 - z)^{-(m+1)}$ on $\mathbb{D}$, both symbol identities Eq. (1) and Eq. (2), and $J_1$-symmetry (`isCSymmetric_genSchwarzConj_iff_kernelEq`), because
  $$\psi(\alpha)\sum_{n=m}^{\infty} \frac{n!}{(n-m)!}\varphi(\alpha)^{n-m} z^n = \frac{4^{m+1}(\alpha z)^m}{(4 - \alpha - z)^{m+1}}$$
  is symmetric in $\alpha$ and $z$, while $a_0 \ne 0$ and $a_1 \ne 0$.
- **Diagnosis of the proof step**: In `main.tex:278–280`, the expansion Eq. (13) omits the leading coefficient $(m+1)\beta(m)^2/\beta(m+1)^2$ of $q(z)/p(z)$ at order $z^1$. Furthermore, when $c_1, c_2$ are computed consistently for $\beta(n) = 1$, the $a_0^3$ and $a_0 a_1$ terms on both sides of Eq. (14) (`main.tex:290–295`) match identically for arbitrary $a_0, a_1$, rather than forcing $a_0 a_1 = 0$.
- **Formalization**:
  - `Papers.arxiv_2204_10489.theorem1_converse_counterexample` constructs the explicit family of counterexamples on $H^2(1)$ for every $m \in \mathbb{N}$.
  - `Papers.arxiv_2204_10489.not_theorem1_converse_only_if` formally refutes the universal implication under all standing Section 1 and Theorem 1 hypotheses, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope and downstream impact**:
  - The sufficiency direction of Theorem 1 for Cases 1–3 ($a_0 = 0 \lor a_1 = 0$, `main.tex:296–312`) holds and is formalized in `Papers.arxiv_2204_10489.theorem1_converse_of_eq_zero`.
  - The forward direction of Theorem 1 (`main.tex:157–172`, `178–266`) holds and is formalized in `Papers.arxiv_2204_10489.theorem1_forward`.
  - Theorems 2, 3, 4, and 5 (`main.tex:317–535`) use only the forward direction of Theorem 1; none depend on the refuted converse necessity claim, and all four are formalized in full.

### 2. Secondary Proof Gaps and Typographical Notes (Non-Blocking)

The following non-blocking issues in the compiled proofs or typography do not affect the truth of the remaining theorem statements and are handled directly in the Lean formalization:

1. **Theorem 3 proof step at $z = 0$ (`main.tex:396–403`)**: The proof evaluates Eq. (19) at $z = 0$ to obtain $\overline{\psi(0)\varphi(0)} = \bar{w}^{m+1}\psi(0)\varphi(0)$ (`main.tex:402`) and divides/cancels $\psi(0)$ to conclude $\overline{\varphi(0)} = \bar{w}\varphi(0)$ (`main.tex:403`). However, by Eq. (2), $\psi(z)$ has a zero of order $m$ at $0$, so $\psi(0) = 0$ whenever $m \ge 1$ and Eq. (20) reduces to $0 = 0$. The conclusion $\overline{\varphi(0)} = \bar{w}\varphi(0)$ remains true: in `Papers/arxiv_2204_10489/HermitianNormal.lean` (`theorem3_of_symbol_formulas`), we instead deduce $\psi(z)(\overline{\varphi(w\bar{z})} - \bar{w}\varphi(z)) = 0$ on $\mathbb{D}$, differentiate $m$ times at $z = 0$, and cancel $\psi^{(m)}(0) \ne 0$.
2. **Lower summation index typos (`main.tex:273–274`, `408`)**: Display equations Eq. (12) (`main.tex:273–274`) and Eq. (21) (`main.tex:408`) print $\sum_{n=1}^\infty$ instead of $\sum_{n=m}^\infty$ in the $p$-series expressions.
3. **Variable domain typo in Theorem 2 proof (`main.tex:353`)**: Line 353 writes "for any $w \in \mathbb{D}$" where $w$ is the fixed conjugation parameter ($|w| = 1$) and the polynomial/series identities hold for $z \in \mathbb{D}$.
4. **Variable typo in Theorem 5 proof (`main.tex:523`, `529`)**: Display Eq. (26) and the line preceding it print $\bar{a}^n$ in place of $\bar{\alpha}^n$.
5. **Derivative order wording (`main.tex:104` vs `108, 111`)**: Line 104 introduces $K_\alpha^{[m]}$ for "positive integer $m$", while lines 108 and 111 explicitly take $m \in \mathbb{N}$ including $m = 0$. All definitions and theorems in the formalization hold for all $m \in \mathbb{N}$.
