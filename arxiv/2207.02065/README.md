# Formalization of *On $\phi$-$\delta$-$S$-primary ideals of Commutative rings* (`arXiv:2207.02065v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source of Ameer Jaber, *On $\phi$-$\delta$-$S$-primary ideals of Commutative rings*, `arXiv:2207.02065v1` (`math.AC`, 2022). Each item has a compiling Lean 4 counterexample on a genuine commutative ring in `Papers/arxiv_2207_02065/Errata.lean` and a sharp amended theorem in `Properties.lean` or `Localization.lean`.

### 1. Example 2.10 (`main.tex:95-97`) and Example 2.34 (`main.tex:248-250`): Associated Element `s = 2` vs. `s = 4`

- **Source statement**: In $R = \mathbb{Z}[x]$ with $I = \langle 4x \rangle$, $\phi_2(I) = I^2 = \langle 16x^2 \rangle$, $\delta_1(I) = \sqrt{I} = \langle 2x \rangle$, and $S = \{2^k : k \ge 0\}$, Example 2.10 claims that $I$ is almost-$\delta_1$-$S$-primary associated to $s = 2 \in S$; Example 2.34 repeats this claim for $P = \langle 4x \rangle$ and $s = 2 \in S$ to deduce that $(P : 2) = \langle 2x \rangle$ is not almost-$\delta_1$-primary.
- **Note**: Taking $a = x$ and $b = 4$ gives $ab = 4x \in \langle 4x \rangle \setminus \langle 16x^2 \rangle$, yet $2a = 2x \notin \langle 4x \rangle = I$ and $2b = 8 \notin \langle 2x \rangle = \delta_1(I)$. In Example 2.34, once $s$ is corrected to $s = 4 = 2^2 \in S$, $(P : 4) = \langle x \rangle$ is prime (hence almost-$\delta_1$-primary).
- **Counterexample and formalization**: `Papers.arxiv_2207_02065.example_2_10_s2_counterexample` (`Errata.lean`) proves `¬ IsPhiDeltaSPrimary twoReduction radicalExpansion S 2 P` in `ℤ[X]`. `example_2_10` (`Properties.lean`) proves the claim at $s = 4 = 2^2 \in S$, and `example_2_34` (`Localization.lean`) gives a valid witness for the general claim of Example 2.34 in `ZMod 24` with $S = \{1, 4, 16\}$, $s = 4$, $P = \bot$, $\phi = \phi_0$, and $\delta = \delta_0$.

### 2. Theorem 2.22 (`main.tex:165-167`) and Corollary 2.23 (`main.tex:170-172`): Omitted Disjointness $(P : a) \cap S = \emptyset$ and $(P : J) \cap S = \emptyset$

- **Source statement**: Theorem 2.22 asserts that if $P$ is a $\phi$-$\delta$-$S$-primary ideal of $R$ associated to $s \in S$ and $(\phi(P) : a) \subseteq \phi(P : a)$ for each $a \in R \setminus P$, then $(P : a)$ is also a $\phi$-$\delta$-$S$-primary ideal of $R$ associated to $s$. Corollary 2.23 makes the analogous assertion for $(P : J)$ when $J \not\subseteq P$, $(\phi(P) : J) \subseteq \phi(P : J)$, and $(\delta(P) : J) \subseteq \delta(P : J)$.
- **Note**: By Definition 2.2(2), a $\phi$-$\delta$-$S$-primary ideal must be disjoint from $S$. The hypotheses $a \notin P$ and $J \not\subseteq P$ ensure $(P : a) \ne R$ and $(P : J) \ne R$, but do not prevent $(P : a) \cap S \ne \emptyset$ or $(P : J) \cap S \ne \emptyset$.
- **Counterexample and formalization**: `Papers.arxiv_2207_02065.thm_2_22_cor_2_23_counterexample` (`Errata.lean`) exhibits $R = \mathbb{Z}/12\mathbb{Z}$, $S = \{1, 4\}$, $s = 4$, $P = \bot$, $\delta = \delta_1$, $\phi = \phi_1$, $a = 3 \notin P$, and $J = \langle 3 \rangle \not\subseteq P$, where all stated hypotheses hold (including $(\phi(P) : b) \subseteq \phi(P : b)$ for every $b \notin P$) yet $4 \in (P : 3) \cap S$ and $4 \in (P : J) \cap S$, so neither $(P : 3)$ nor $(P : J)$ is $\phi$-$\delta$-$S$-primary. `IsPhiDeltaSPrimary.colon_singleton` and `IsPhiDeltaSPrimary.colon_ideal` (`Properties.lean`) prove both statements with the explicit disjointness hypothesis added.

### 3. Proposition 2.26 (`main.tex:186-188`): Compatibility of $\delta$ with $I \cap P$ and $IP$

- **Source statement**: Proposition 2.26 asserts that if $I$ is $\phi$-$\delta$-$S$-primary associated to $s \in S$ with $\phi(J) = \phi(I)$ for every ideal $J \subseteq I$, and $P$ is an ideal with $P \cap S \ne \emptyset$, then $I \cap P$ and $IP$ are $\phi$-$\delta$-$S$-primary ideals of $R$.
- **Note**: The proof uses $\delta(I) \cap \delta(P) = \delta(I \cap P)$ (and the corresponding inclusion for $IP$), which does not follow from the axioms of an expansion function (Definition 2.1(1)).
- **Counterexample and formalization**: `Papers.arxiv_2207_02065.prop_2_26_counterexample` (`Errata.lean`) takes $R = \mathbb{Q}[X][Y]$, $S = \{X^k : k \ge 0\}$, $I = \langle Y^2 \rangle$, $P = \langle X \rangle$, $\phi = \phi_0$, and $\delta(J) = J$ if $J \subseteq \langle XY^2 \rangle$ else $\sqrt{J}$; all hypotheses hold, yet $I \cap P = IP = \langle XY^2 \rangle$ fails Definition 2.2(2) at $(a, b) = (Y, XY)$ for every $u \in S$. `IsPhiDeltaSPrimary.inf_of_not_disjoint` and `IsPhiDeltaSPrimary.mul_of_not_disjoint` (`Properties.lean`) prove both assertions under $\delta(I) \cap \delta(P) \subseteq \delta(I \cap P)$ and $\delta(I) P \subseteq \delta(IP)$.

### 4. Proposition 2.27(2) (`main.tex:192-196`): Properness and $S$-Disjointness of $\phi(I)$

- **Source statement**: For $\phi \ne \phi_\emptyset$ satisfying $\phi(P) = \phi^2(P)$ for all ideals $P$, Proposition 2.27(2) states that if every $\phi$-$\delta$-$S$-primary ideal of $R$ is $\delta$-primary, then $\phi(I)$ is $\delta$-primary for every $I \in \mathfrak{J}(R)$ (and every $\delta$-$S$-primary ideal is $\delta$-primary).
- **Note**: A $\delta$-primary ideal must be proper ($\ne R$), whereas for $I = R$ and $\phi = \phi_1$ (the identity reduction), $\phi(R) = R$ is not proper; moreover, even for a proper ideal $I \ne R$ with $0 \notin S$, $\phi(I)$ must be disjoint from $S$ to apply (1) to $\phi(I)$.
- **Counterexample and formalization**: `Papers.arxiv_2207_02065.prop_2_27_counterexample` (`Errata.lean`) verifies the properness obstruction on $R = \mathbb{Z}/2\mathbb{Z}$ with $S = \{1\}$, $\phi = \phi_1$, $\delta = \delta_0$, and $I = \top$, and `Papers.arxiv_2207_02065.prop_2_27_proper_counterexample` verifies the $S$-disjointness obstruction on $R = \mathbb{Z}$ with $S = \mathbb{Z} \setminus \{0\}$, $\phi = \phi_1$, $\delta = \delta_0$, and $I = \langle 4 \rangle \ne \top$. `forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff` (`Localization.lean`) states the sharp equivalence for ideals $I$ satisfying $\phi(I) \ne \top$ and $\operatorname{Disjoint} \phi(I) S$.

### 5. Corollary 2.29(2) (`main.tex:208-212`): $\{0\}$ Being Primary vs. $R$ Being a Domain

- **Source statement**: Corollary 2.29 asserts that every weakly-$S$-primary ideal of $R$ is primary if and only if $R$ is a domain and every $S$-primary ideal of $R$ is primary.
- **Note**: Specializing Proposition 2.27 to $\phi = \phi_0$ ($\phi_0(I) = \{0\}$) and $\delta = \delta_1$ ($\delta_1(I) = \sqrt{I}$) yields that $\{0\}$ is a primary ideal of $R$, which is strictly weaker than $R$ being an integral domain.
- **Counterexample and formalization**: `Papers.arxiv_2207_02065.cor_2_29_counterexample` (`Errata.lean`) shows that in $R = \mathbb{Z}/4\mathbb{Z}$ with $S = \{1\}$, every weakly-$S$-primary ideal ($\bot$ and $\langle 2 \rangle$) is primary, yet $\mathbb{Z}/4\mathbb{Z}$ is not a domain ($2 \cdot 2 = 0$). `forall_isWeaklySPrimary_imp_isPrimary_iff` (`Localization.lean`) proves the equivalence with `(⊥ : Ideal R).IsPrimary` in place of `IsDomain R`.

### 6. Corollaries 2.28 (`main.tex:200-204`) and 2.29 (`main.tex:208-212`): Omitted Condition $0 \notin S$

- **Source statement**: Corollaries 2.28 and 2.29 assume $S$ is a multiplicative subset of $R$ without explicitly requiring $0 \notin S$ (note that the paper elsewhere permits $0 \in S$, e.g., $s_2 = 0 \in S_2$ in Corollary 4.5), and conclude that if every weakly-$S$-prime (resp. weakly-$S$-primary) ideal of $R$ is prime (resp. primary), then $R$ is an integral domain (resp. $\{0\}$ is primary).
- **Note**: When $0 \in S$, no ideal $I$ of $R$ is disjoint from $S$, so the antecedent "every weakly-$S$-prime (or weakly-$S$-primary) ideal is prime (or primary)" holds vacuously for every commutative ring $R$, including rings such as $\mathbb{Z}/6\mathbb{Z}$ where neither `IsDomain` nor `(⊥ : Ideal R).IsPrimary` holds.
- **Counterexample and formalization**: `Papers.arxiv_2207_02065.cor_2_28_cor_2_29_zero_in_S_counterexample` (`Errata.lean`) verifies this on $R = \mathbb{Z}/6\mathbb{Z}$ with $S = R$. `forall_isWeaklySPrime_imp_isPrime_iff` and `forall_isWeaklySPrimary_imp_isPrimary_iff` (`Localization.lean`) include the explicit disjointness hypothesis `Disjoint ((⊥ : Ideal R) : Set R) (S : Set R)` ($0 \notin S$).

## Source & Attribution

- **Title**: *On $\phi$-$\delta$-S-primary ideals of commutative rings*
- **Author(s)**: Ameer Jaber
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.02065 (`arXiv:2207.02065v1`); arXiv math.AC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, remarks, lemmas, propositions, theorems, and corollaries in Sections 2–4 of Ameer Jaber, *On $\phi$-$\delta$-$S$-primary ideals of Commutative rings* (`arXiv:2207.02065v1`), inside `namespace Papers.arxiv_2207_02065` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are stated on canonical Mathlib algebraic carriers:

- `Ideal R` and `Submonoid R` for ideals and multiplicative subsets of a commutative ring `R`;
- `Ideal.radical` and `Submodule.colon` (`(I : J)`) for radical ideals and ideal quotients;
- `Submonoid.saturation` and `Localization S` (`IsLocalization`) for saturated multiplicative subsets and localizations;
- `Ideal.Quotient.mk` (`R ⧸ J`) and `Ideal.comap` / `Ideal.map` for ring homomorphisms and quotients;
- `Ideal.prod` and `Submonoid.prod` on `R₁ × R₂` for direct products of commutative rings.

Six statements in `arXiv:2207.02065v1` require mild side conditions or adjusted parameters as written (Example 2.10 / Example 2.34 at `s = 2` vs `s = 4`, Theorem 2.22 / Corollary 2.23 disjointness with `S`, Proposition 2.26 compatibility of `δ` with `⊓` and `*`, Proposition 2.27(2) properness and `S`-disjointness of `φ(I)`, Corollary 2.29(2) `(⊥ : Ideal R).IsPrimary` vs `IsDomain R`, and Corollaries 2.28–2.29 `0 ∉ S`). Each is formalized with its sharp corrected hypotheses in `Properties.lean` and `Localization.lean`, and compiling counterexamples to the unamended statements on genuine commutative rings are formalized in `Errata.lean` and documented in `## Formalization Notes`.

## Module Structure

| Module | Paper Section & Results |
|:--- |:--- |
| `Papers/arxiv_2207_02065/Defs.lean` | Definitions 2.1–2.2 (`IdealExpansion`, `IdealReduction`, `IdealReductionWithEmpty`, `IsDeltaSPrimary`, `IsPhiDeltaSPrimary`, `IsPhiDeltaPrimary`, `IsDeltaPrimary`), Examples 2.3–2.4, Remark 2.5, Examples 2.6(1)–(2) and 2.9 (`ZMod 12`, `ZMod 80`). |
| `Papers/arxiv_2207_02065/Properties.lean` | Propositions 2.7–2.8, Example 2.10 (`ℤ[X]`), Proposition 2.11–Corollary 2.14, Theorem 2.15–Corollary 2.16, Proposition 2.17–Corollary 2.19, Theorems 2.20–2.21, amended Theorem 2.22–Corollary 2.23, Proposition 2.24–Corollary 2.25, and amended Proposition 2.26. |
| `Papers/arxiv_2207_02065/Localization.lean` | Amended Proposition 2.27–Corollary 2.29, Remark 2.30–Proposition 2.32 (`Submonoid.saturation`), Theorem 2.33 (`Localization S`, plus non-vacuity witness), and Example 2.34 (`ZMod 24`). |
| `Papers/arxiv_2207_02065/Homomorphisms.lean` | Section 3 $(\phi,\delta)$-$(\psi,\gamma)$-homomorphisms (`IsPhiDeltaHom`), Remark 3.1, Theorem 3.2, Theorem 3.3 (Correspondence Theorem), Theorem 3.4 (quotients), Definition 3.5–Theorem 3.6, Lemma 3.7–Corollary 3.8, Theorem 3.9, Definition 3.10–Theorem 3.11 (`IsTwinZero`, `IsTwinZeroFree`), and non-vacuity witness. |
| `Papers/arxiv_2207_02065/DirectProduct.lean` | Section 4 product operators (`prodExpansion`, `prodReduction`), Theorems 4.1–4.4, Corollary 4.5 on $R_1 \times R_2$, and non-vacuity witnesses. |
| `Papers/arxiv_2207_02065/Errata.lean` | Compiling counterexamples on `ℤ[X]`, `ZMod 12`, `ℚ[X][Y]`, `ZMod 2`, `ℤ`, `ZMod 4`, and `ZMod 6` for the six formalization notes in `## Formalization Notes`. |
| `Papers/arxiv_2207_02065.lean` | Root module re-exporting all six submodules. |
