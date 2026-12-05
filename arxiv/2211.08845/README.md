# Compact and order bounded sum of weighted differentiation composition operators (`arXiv:2211.08845v1`)

Lean 4 formalization of **Aakriti Sharma and Ajay K. Sharma**, *"Compact and order bounded sum of weighted differentiation composition operators"* (`arXiv:2211.08845v1`, `Sum_of_WCO.tex`).

## Source & Attribution

- **Title**: *Compact and order bounded sum of weighted differentiation composition operators*
- **Author(s) / Creators**: Aakriti Sharma and Ajay K. Sharma (arXiv submitter metadata: Aakriti Sharma)
- **Retained Copyright Notice**: Copyright © 2022 Aakriti Sharma and Ajay K. Sharma (retained under CC BY 4.0)
- **Source**: [arXiv:2211.08845](https://arxiv.org/abs/2211.08845) (`arXiv:2211.08845v1`); arXiv math.FA (2022)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Distributed without warranties or representations of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: Adapted work — AI-generated Lean 4 formalization and companion `README.md` documentation translating and formalizing the definitions, theorems, and proofs of the source preprint in Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors, copyright holders, or arXiv is implied.

## Mathematical Scope

All definitions, preliminary lemmas, and main characterizations from Sections 1–5 of `arXiv:2211.08845v1` are formalized inside `namespace Papers.arxiv_2211_08845` on the canonical function spaces in `PaperLib.Analysis.Complex.WeightedBanach.*` ($H_\nu^\infty(\mathbb{D})$, $H^\infty(\mathbb{D})$, $A^{-\alpha}(\mathbb{D})$, $A_\alpha^p(\mathbb{D})$, and $H^p(\mathbb{D})$):

- **Section 2 (Preliminaries, Lemmas 1–4)**: Monomial norm asymptotics (`lemma_1_monomial_norm_*`), higher-derivative pointwise bounds (`lemma_2_deriv_bound_*`), Möbius test-function norm bounds (`lemma_3_test_norm_*`), and sequential compactness characterizations (`isCompactDiskOperator_iff_bounded_and_tendsto_zero`, `lemma_4_compact_iff_*`).
- **Section 3 (Boundedness, Theorem 1 Parts (A) & (B))**: Pairwise equivalences characterizing boundedness of $S_{\vec{u},\tau}^n : X \to H_\nu^\infty(\mathbb{D})$ across $X \in \{H^\infty, A^{-\alpha}, A_\alpha^p, H^p\}$ (`theorem_1A_hInfty`, `theorem_1A_growth`, `theorem_1B_bergman`, `theorem_1B_hardy`).
- **Section 4 (Compactness, Theorem 2 Parts (A) & (B))**: Pairwise equivalences characterizing compactness of $S_{\vec{u},\tau}^n : X \to H_\nu^\infty(\mathbb{D})$ across $X \in \{A^{-\alpha}, H^\infty, A_\alpha^p, H^p\}$ (`theorem_2A_growth`, `theorem_2A_hInfty`, `theorem_2B_bergman`, `theorem_2B_hardy`).
- **Section 5 (Order Boundedness, Theorem 3 Parts (A) & (B))**: Pairwise equivalences characterizing order boundedness of $S_{\vec{u},\tau}^n : X \to L^q(\mu)$ across $X \in \{H^\infty, A^{-\alpha}, A_\alpha^p, H^p\}$ (`theorem_3A_hInfty`, `theorem_3A_growth`, `theorem_3B_bergman`, `theorem_3B_hardy`) together with weighted Bergman target specializations (`theorem_3A_hInfty_bergmanTarget`, `theorem_3A_growth_bergmanTarget`, `theorem_3B_bergman_bergmanTarget`, `theorem_3B_hardy_bergmanTarget`).

Five minor discrepancies between the literal displayed formulas in `Sum_of_WCO.tex` (`arXiv:2211.08845v1`) and the proofs/intended statements are resolved with sharp repairs and formal counterexamples under `## Formalization Notes` below.

## Formalization Notes

1. **Quantifier order in the definition of order boundedness (`Sum_of_WCO.tex:98`, `arXiv:2211.08845v1`)**:
   - The text defines $S : X \to L^q(\mu)$ to be order bounded if *"for each $f$ in $B_X$ there is a nonnegative element $h$ in $L^q(\mu)$ such that $|Sf| \le h$"*, which holds trivially for every map into $L^q(\mu)$ by taking $h = |Sf|$. The proof of Theorem 3(A)(i) $\Rightarrow$ (v) (`Sum_of_WCO.tex:504`) uses the standard uniform Banach-lattice order bound $\exists h \in L^q(\mu)_+, \forall f \in B_X, |Sf| \le h$.
   - Formal disproof of the reversed quantifier order: `Papers.arxiv_2211_08845.disproof_def_order_bounded_quantifier_order` (`Witnesses.lean`), on $X = A_0^1(\mathbb{D})$, $n = 0$, $\tau(z) = z$, $u_0(z) = 1$, $q = 1$, $\mu = dA_0$.
   - Formal repair: `Papers.arxiv_2211_08845.IsOrderBoundedDiskOperator` (`Defs.lean`).

2. **Sign of the exponent in Lemma 1 for $A^{-\alpha}(\mathbb{D})$ (`Sum_of_WCO.tex:121`, `arXiv:2211.08845v1`)**:
   - Lemma 1 prints $\|p_n\|_{A^{-\alpha}} \asymp n^\gamma$ ($\gamma = \alpha > 0$), whereas $\|p_n\|_{A^{-\alpha}} = \sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |z|^n \asymp n^{-\alpha} = n^{-\gamma}$ (consistent with Theorems 1(A)(e), 2(A)(v), and 3(A)(v), which multiply by $n^\gamma$).
   - Formal disproof: `Papers.arxiv_2211_08845.disproof_lemma_1_growth_sign` (`Witnesses.lean`), refuting any lower bound $c m^\alpha \le \|p_m\|_{A^{-\alpha}}$ for every $\alpha > 0$.
   - Formal repair: `Papers.arxiv_2211_08845.lemma_1_monomial_norm_growth` (`Defs.lean`).

3. **Inclusion of the $m = 0$ constant monomial in Theorems 1(A)(e) and 3(A)(v) (`Sum_of_WCO.tex:155, 496`, `arXiv:2211.08845v1`)**:
   - When $\gamma = \alpha > 0$, the printed weight $m^\gamma$ vanishes at $m = 0$, leaving $p_0(z) = 1$ unconstrained, although the proof (`Sum_of_WCO.tex:179–182`) uses boundedness of $S_{\vec{u},\tau}^n(p_0)$.
   - Formal disproofs: `Papers.arxiv_2211_08845.disproof_theorem_1A_e_missing_zero` and `Papers.arxiv_2211_08845.disproof_theorem_3A_v_missing_zero` (`Witnesses.lean`), on $X = A^{-1}(\mathbb{D})$, $n = 0$, $\tau(z) = 0$.
   - Formal repair: `Papers.arxiv_2211_08845.HasBoundedMonomialWeightedNorm` (`Boundedness.lean`) and `Papers.arxiv_2211_08845.HasLqMonomialWeightedSup` (`OrderBoundedness.lean`) weight $p_m$ by $\max(1, m^\gamma)$.

4. **Condition `(iv)` in Theorem 2(A) for $X = H^\infty(\mathbb{D})$ (`Sum_of_WCO.tex:329`, `arXiv:2211.08845v1`)**:
   - For $X = H^\infty(\mathbb{D})$ ($\gamma = 0$), $f_a \equiv 1$ and $\sigma_a(z)^k \to a^k$ locally uniformly on $\mathbb{D}$ as $|a| \to 1$, so $\|S_{\vec{u},\tau}^n(f_a \sigma_a^k)\|_{H_\nu^\infty}$ does not tend to $0$ for any $0 \le k \le n$ whenever $u_0 \not\equiv 0$ (consistent with `Sum_of_WCO.tex:362, 388`, which assume $\gamma > 0$).
   - Formal disproof: `Papers.arxiv_2211_08845.disproof_theorem_2A_iv_hInfty` (`Witnesses.lean`), proving that for every $n \in \mathbb{N}$ and every $k \le n$ on $X = H^\infty(\mathbb{D})$ with $u_0 \equiv 1$, $u_j \equiv 0$ ($j > 0$), $\tau \equiv 0$, $\nu \equiv 1$, the operator is compact and satisfies `(ii)` and `(v)` while `(iv)` fails.
   - Formal repair: `Papers.arxiv_2211_08845.theorem_2A_growth` (`CompactnessTheorems.lean`) proves the full 5-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` for $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$), and `Papers.arxiv_2211_08845.theorem_2A_hInfty` proves the exact 4-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (v)` for $X = H^\infty(\mathbb{D})$.

5. **Extraneous $\sup_{z \in \mathbb{D}}$ inside the $L^q(\mu)$ integrability conditions in Theorem 3(A)(ii)–(iii) (`Sum_of_WCO.tex:491–494`, `arXiv:2211.08845v1`)**:
   - The displayed statement writes $\sup_{z \in \mathbb{D}} \sum_{k=0}^n |u_k(z)|/(1 - |\tau(z)|^2)^{k+\gamma} \in L^q(\mu)$ and $\sup_{z \in \mathbb{D}} |u_k(z)|/(1 - |\tau(z)|^2)^{k+\gamma} \in L^q(\mu)$, whereas the proof (`Sum_of_WCO.tex:519, 532, 551, 581, 589–590`) uses the pointwise functions $Q_k(z) = |u_k(z)|/(1 - |\tau(z)|^2)^{k+\gamma} \in L^q(\mu)$.
   - Formal disproof: `Papers.arxiv_2211_08845.disproof_theorem_3A_ii_sup_outside_integral` (`Witnesses.lean`), on $X = H^\infty(\mathbb{D})$, $n = 0$, $q = 1$, $\mu = dA_0$, $\tau \equiv 0$, $u_0(z) = (1 - z)^{-1/2}$.
   - Formal repair: `Papers.arxiv_2211_08845.HasLqDiskUnweightedQuotientSum` and `Papers.arxiv_2211_08845.HasLqDiskUnweightedQuotient` (`OrderBoundedness.lean`).

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2211_08845.lean`](Papers/arxiv_2211_08845/) | Top-level umbrella re-exporting all submodules |
| [`Papers/arxiv_2211_08845/Defs.lean`](Papers/arxiv_2211_08845/Defs.lean) | Operator $S_{\vec{u},\tau}^n$, operator predicates, boundary conditions, and Lemmas 1–3 |
| [`Papers/arxiv_2211_08845/KernelEstimates.lean`](Papers/arxiv_2211_08845/KernelEstimates.lean) | Binomial and rising-factorial series estimates for $S_{\vec{u},\tau}^n(f_a \sigma_a^k)$ |
| [`Papers/arxiv_2211_08845/Boundedness.lean`](Papers/arxiv_2211_08845/Boundedness.lean) | Section 3 boundedness equivalences (Theorem 1, Parts (A) and (B)) |
| [`Papers/arxiv_2211_08845/Compactness.lean`](Papers/arxiv_2211_08845/Compactness.lean) | Sequential compactness (Lemma 4) and Section 4 `(iv) ⇒ (iii)` / `(ii) ⇒ (i)` steps |
| [`Papers/arxiv_2211_08845/CompactnessHInfty.lean`](Papers/arxiv_2211_08845/CompactnessHInfty.lean) | Coefficient bounds and weighted-sum small-gain proof of `(v) ⇒ (iii)` for $H^\infty(\mathbb{D})$ |
| [`Papers/arxiv_2211_08845/CompactnessTheorems.lean`](Papers/arxiv_2211_08845/CompactnessTheorems.lean) | Concrete Lemma 4 instantiations and Section 4 main compactness equivalences (Theorem 2, Parts (A) and (B)) |
| [`Papers/arxiv_2211_08845/OrderBoundedness.lean`](Papers/arxiv_2211_08845/OrderBoundedness.lean) | Section 5 order-boundedness equivalences (Theorem 3, Parts (A) and (B)) and weighted Bergman target specializations |
| [`Papers/arxiv_2211_08845/Witnesses.lean`](Papers/arxiv_2211_08845/Witnesses.lean) | Formal counterexamples for source discrepancies and joint non-vacuity witness across Theorems 1, 2, and 3 |
