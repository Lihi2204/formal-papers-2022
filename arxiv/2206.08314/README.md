# On Local Existence of Solutions for Nonlinear Systems of Cauchy-Riemann Operator of Any Order in the Plane

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yifei Pan, *On local existence of solutions for nonlinear systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`).

## Summary & Scope

Every compiled definition, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2206.08314v1`) is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All declarations live in `namespace Papers.arxiv_2206_08314`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (Wirtinger derivatives, Hölder spaces, Bochner/Lebesgue and circle integrals, Cauchy–Pompeiu formulas, and Banach fixed-point spaces).

Unnumbered expository remarks in Section 1.1–1.2 discussing classical literature (Lewy/Mizohata non-existence examples and Ahlfors/Osserman theorems) are background commentary rather than formal statements of the paper.

## Module Map

| Module | Contents | Paper Reference |
| --- | --- | --- |
| `Papers/arxiv_2206_08314/Defs.lean` | Wirtinger derivatives on closed disks, Hölder seminorms & weighted norms, Wirtinger Taylor polynomials, integral operators `T`, `T̄`, `S`, `S_b`, `^{k+2} T`, `T^ν T̄^μ`, jet spaces & `IsRhsC1Alpha` | Sections 1–4 |
| `Papers/arxiv_2206_08314/HolderSpaces.lean` | Banach algebra `DiskHolderSpace α R`, Wirtinger Taylor remainder estimates, counterexample for omitted binomial factor | Lemmas 2.1–2.2 |
| `Papers/arxiv_2206_08314/VanishingSpaces.lean` | Vanishing-order norm estimates and Banach space `DiskCkAlphaZeroSpace k α R` (`C_0^{k+α}(D_R)`) | Lemmas 2.3–2.5 |
| `Papers/arxiv_2206_08314/PompeiuIntegrals.lean` | Cauchy–Pompeiu formulas on disks, iterated formula, disk/annulus monomial integral identities | Lemmas 3.1–3.2, 3.5, 3.7–3.8, Corollary 3.6 |
| `Papers/arxiv_2206_08314/HardyLittlewood.lean` | Hardy–Littlewood regularity on disks, unit-circle singular integral bound, derivatives & orthogonality of `S_b` | Section 3.2 |
| `Papers/arxiv_2206_08314/CauchyRegularity.lean` | Continuity and `C^{1+α}` regularity of `T` and `^2 T` | Lemma 3.3 |
| `Papers/arxiv_2206_08314/BoundaryHolder.lean` | Identity `^2 T f = T(∂ f) - S_b f` | Lemma 3.10 |
| `Papers/arxiv_2206_08314/HighOrderDeriv.lean` | Sup-norm bound for `^{k+2} T f`, interior Wirtinger differentiability of `^{k+1} T f`, decomposition of `^{k+2} T f` | Theorem 3.4 (interior), Lemmas 3.9, 3.11 |
| `Papers/arxiv_2206_08314/HighOrderOperator.lean` | Hölder estimates for `∂^k S_b f`, `^{k+2} T f`, `^{k+2} T̄ f`; full `C^{k+1+α}` regularity; `‖T h‖^{(k+1)} ≤ C ‖h‖^{(k)}` and `‖T^ν T̄^μ h‖^{(m)} ≤ C ‖h‖` | Lemmas 3.12, 3.14; Theorems 3.4, 3.13, 3.15 |
| `Papers/arxiv_2206_08314/IterationAndJets.lean` | Parameterized Banach contraction & Picard iteration, jet range & Lipschitz bounds, nonlinear composition estimates | Lemmas 4.1–4.3, Section 4.2.1–4.2.2 |
| `Papers/arxiv_2206_08314/LocalExistence.lean` | Operator `Θ`, zero and general initial-value existence, main local existence theorem, first-order corollary, concrete non-vacuity checks | Section 4.2, Section 5, Theorem 1.1, Corollary 1.2 |
| `Papers/arxiv_2206_08314.lean` | Umbrella re-exporting all modules | Full paper |

## Main Results

- **Theorem 1.1**: `Papers.arxiv_2206_08314.theorem_1_1_local_existence` and `theorem_1_1_local_existence_on_disk` (`LocalExistence.lean`)
- **Corollary 1.2**: `Papers.arxiv_2206_08314.corollary_1_2_first_order` (`LocalExistence.lean`)
- **Theorem 3.4**: `Papers.arxiv_2206_08314.cauchyGreenOp_isDiskCkAlpha` (`HighOrderOperator.lean`)
- **Theorem 3.13**: `Papers.arxiv_2206_08314.exists_const_holderSeminorm_highOrderCauchyOp_le` and `exists_const_holderSeminorm_conjHighOrderCauchyOp_le` (`HighOrderOperator.lean`)
- **Theorem 3.15**: `Papers.arxiv_2206_08314.iteratedCauchyOp_isDiskCkAlpha` and `exists_const_diskCkNorm_iteratedCauchyOp_le` (`HighOrderOperator.lean`)
- **Lemma 4.1**: `Papers.arxiv_2206_08314.lemma_4_1_iteration` and `lemma_4_1_existsUnique` (`IterationAndJets.lean`)
- **Non-vacuity witnesses**: `Papers.arxiv_2206_08314.nonvacuity_dbar_sq_example` and `nonvacuity_second_order_system_example` (`LocalExistence.lean`)

## Formalization Notes

- **Wirtinger Taylor binomial coefficient (`main.tex`, lines 167–184, 276, and 612, `arXiv:2206.08314v1`)**: Along the line segment $t \mapsto t z' + (1 - t) z$, repeated application of the Wirtinger chain rule produces the binomial multiplicity $\binom{l}{i}$ inside the degree-$l$ term:
  $$P_k(z', z) = \sum_{l=0}^k \frac{1}{l!} \sum_{i+j=l} \binom{l}{i} \partial^i \bar\partial^j f(z) (z' - z)^i (\bar z' - \bar z)^j = \sum_{l=0}^k \sum_{i+j=l} \frac{1}{i!\,j!} \partial^i \bar\partial^j f(z) (z' - z)^i (\bar z' - \bar z)^j.$$
  In Lemma 2.2 (lines 167–184) and the displayed formulas for $P_k$ (line 276) and $\Theta^i$ (line 612), the factor $\binom{l}{i}$ is omitted inside $\sum_{i+j=l}$. When $\sum_{i+j=l}$ is summed over distinct pairs $(i, j) \in \mathbb{N}^2$ with $i + j = l$, the stated remainder inequality fails for $f(z) = z \bar z$ at $k = 2$, $z = 0$, $z' = R$ for every $R > 0$ and $\alpha \ge 0$, as verified by `Papers.arxiv_2206_08314.wirtingerTaylor_omitted_choose_counterexample` (`HolderSpaces.lean`). Including $\binom{l}{i}$ (equivalently $1/(i!\,j!)$) in `wirtingerTaylor` (`Defs.lean`) restores Lemma 2.2 (`wirtingerTaylor_remainder_sharp_le`, `wirtingerTaylor_remainder_le` in `HolderSpaces.lean`) and ensures `taylorSub` (`LocalExistence.lean`) maps $C^{m+\alpha}(D_R)$ into $C_0^{m+\alpha}(D_R)$, leaving all downstream lemmas, Theorem 1.1, and Corollary 1.2 intact.

## Source & Attribution

- **Title**: *On local existence of solutions for nonlinear systems of Cauchy-Riemann operator of any order in the plane*
- **Author(s)**: Yifei Pan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.08314 (`arXiv:2206.08314v1`); arXiv math.CV (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
