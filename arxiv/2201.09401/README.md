# `arxiv-2201.09401` — Hochschild Cohomology, Monoid Objects and Monoidal Categories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Magnus Hellstrøm-Finnsen, *Hochschild cohomology, monoid objects and monoidal categories*, *Bull. Iran. Math. Soc.* (2020), DOI `10.1007/s41980-020-00443-0` (`arXiv:2201.09401v1`, compiled TeX source `hochschild_bims_jul_rev_submission.tex`).

## Formalization Notes

Compiled TeX source: `hochschild_bims_jul_rev_submission.tex` (Magnus Hellstrøm-Finnsen, *Hochschild cohomology, monoid objects and monoidal categories*, *Bull. Iran. Math. Soc.* (2020), `arXiv:2201.09401v1`).

---

### Note 1: Additivity of Tensor Whiskering (`MonoidalPreadditive`) in Sections 2 and 3

1. **Source location and text (`hochschild_bims_jul_rev_submission.tex`, Section 2, `lines 1210–1214`, Definition 2.5, and Section 3, Definition 3.6, Theorem 3.7, Theorem 3.8)**:
   - `lines 1210–1214` define an $\mathbf{Ab}$-enriched category solely by requiring hom-sets to be abelian groups with $\mathbb{Z}$-bilinear composition:
     > An arbitrary category $\mathscr{K}$ is said to be *$\mathbf{Ab}$-enriched* if the hom-sets are abelian groups and the composition is bilinear over the integers.
   - Definition 2.5, Definition 3.6, Theorem 3.7, and Theorem 3.8 assume only that $\mathscr{K}$ is an $\mathbf{Ab}$-enriched monoidal category, without requiring the monoidal product $\otimes$ (equivalently, left and right whiskering) to be additive in each argument.

2. **Note**:
   - Under `Preadditive` + `MonoidalCategory` alone, the outer coface maps $f \mapsto \omega \circ (f \otimes 1_M)$ and $f \mapsto \nu \circ (1_M \otimes f) \circ \alpha^1$ need not preserve zero or addition of morphisms, so $d^k$ and $\delta^i$ fail to be morphisms in $\mathbf{Ab}$ and $d^{k+1} \circ d^k = 0$ can fail even on $f = 0$.
   - Specifically, take $\mathscr{K} = \mathbf{Ab}$ (`AddCommGrpCat.{0}`) equipped with its categorical biproduct (cartesian) monoidal structure $(\mathbf{Ab}, \times, 0)$, which is genuinely `Preadditive` and a `MonoidalCategory`. Let $M = \mathbb{Z}$ be the monoid object with unit $\eta = 0 : 0 \to \mathbb{Z}$ and addition $\mu(a, b) = a + b$, and $X = \mathbb{Z}$ its regular bimodule. Evaluating the outer right-action term $f \mapsto \omega \circ (f \otimes 1_{\mathbb{Z}})$ on $f = 0 : \mathbb{Z} \to \mathbb{Z}$ yields $(a, b) \mapsto 0(a) + b = b$, which sends $(0, 1) \mapsto 1 \ne 0$. Hence it fails $0 \mapsto 0$ and additivity, and $d^1(d^0(0)) = d^1(0) \ne 0$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2201_09401/BenchmarksAndErrata.lean`)**:
   - `Papers.arxiv_2201_09401.biproductAddCommGrp_not_monoidalPreadditive`: proves `¬ MonoidalPreadditive AddCommGrpCat.{0}` under `AddCommGrpCat.cartesianMonoidalCategory`.
   - `Papers.arxiv_2201_09401.biproductAddCommGrp_literal_d1_zero_ne_zero`: exhibits `biproductIntMon` (`Mon AddCommGrpCat.{0}`) and its regular bimodule, proving that the outer right-action map at $f = 0$ evaluates to $1 \ne 0$ at `(0, 1)`, fails additivity at `0 + 0`, and violates `d^1(d^0(0)) = 0`.

4. **Amended formulation (`Papers/arxiv_2201_09401/HochschildCochainComplex.lean`, `HochschildCosimplicial.lean`, `HochschildComparison.lean`)**:
   - Adding `[MonoidalPreadditive C]` alongside `[Preadditive C]` and `[MonoidalCategory C]` makes all coface morphisms `AddMonoidHom`s in `AddCommGrpCat.{v}`, ensuring `d^{k+1} ∘ d^k = 0` (`hochschildNatDiff_comp_hochschildNatDiff`), the cosimplicial object axioms (`hochschildCosimplicialObject`), and the comparison theorem (`hochschildCosimplicialComplexIso`).

---

### Note 2: Indexing, Front-Pair Multiplication, and Degree-`0` Whiskering in Definition 2.5 and Definition 3.6

1. **Source location and text (`hochschild_bims_jul_rev_submission.tex`, Section 2, Definition 2.5, `lines 1384–1403`, and Section 3, Definition 3.6, `lines 1568–1581`)**:
   - `lines 1386–1387` (`k = 0` in Definition 2.5):
     > $M \xrightarrow{\lambda_M^{-1}} \mathbb{1} \otimes M \xrightarrow{1_M \otimes f} X \otimes M \xrightarrow{\omega} X$
     > $- M \xrightarrow{\rho_M^{-1}} M \otimes \mathbb{1} \xrightarrow{f \otimes 1_M} M \otimes X \xrightarrow{\nu} X$.
   - `lines 1389–1402` (`k > 0` in Definition 2.5):
     > The differential, $d^k : \mathrm{Hom}_{\mathscr{K}}(M^{\otimes k}, X) \to \mathrm{Hom}_{\mathscr{K}}(M^{\otimes (k+1)}, X)$, evaluated on $f$ is defined to be the alternating sum, $\sum_{i=0}^{k} (-1)^i \chi_i$, ... For $i = 0$ ... $\chi_0$ ... For $i = k$ ... $\chi_k$ ... For $0 < i < k$, we get the inner summands $\chi_i$ ... $\alpha_{M^{\otimes i}, M, M} \otimes 1_M \cdots$ and $1_{M^{\otimes i}} \otimes \mu \otimes \cdots$.
   - `lines 1568–1581` (`k > 0` in Definition 3.6): defines $\delta^i : A^k \to A^{k+1}$ likewise only for $i \in \{0, 1, \dots, k\}$ with $\delta^k$ as the outer right-action map and inner terms only for $0 < i < k$, whereas Theorem 3.8 (`line 1718`) sums $d^k = \sum_{i=0}^{k+1} (-1)^i \delta^i$.

2. **Note**:
   - At $k = 0$ (`lines 1386–1387`), the labels $1_M \otimes f$ and $f \otimes 1_M$ are swapped: for $f : \mathbb{1} \to X$, the typed maps are $f \otimes 1_M : \mathbb{1} \otimes M \to X \otimes M$ and $1_M \otimes f : M \otimes \mathbb{1} \to M \otimes X$ (as written in `lines 1564–1565`).
   - At $k > 0$, there are $k + 2$ summands (indexed $0 \le i \le k + 1$), consisting of the left outer map ($i = 0$), the $k$ adjacent multiplications on $M^{\otimes (k+1)}$ ($1 \le i \le k$, starting with the front-pair multiplication $\mu \otimes 1_M \cdots$ described in `lines 1300–1309` and continuing with $1_{M^{\otimes r}} \otimes \mu \otimes \cdots$ for $1 \le r \le k - 1$), and the right outer map ($i = k + 1$). Summing only $0 \le i \le k$ omits the front-pair multiplication term (and for $k = 1$, leaves no $\mu$ term at all, giving $d^1_{\mathrm{lit}}(g)(m_1, m_2) = m_1 \cdot g(m_2) - g(m_1) \cdot m_2$).
   - Taking $\mathscr{K} = \mathrm{Mod}_{\mathbb{Z}}$ (`ModuleCat.{0} ℤ`) and $M = X = M_2(\mathbb{Z})$ with $x(1) = E_{11}$, we have $d^0(x)(y) = \pm (y E_{11} - E_{11} y)$, and evaluating the literal two-term $d^1_{\mathrm{lit}}(d^0(x))$ on $E_{12} \otimes E_{21}$ gives $\pm 2 E_{11} \ne 0$, giving a counterexample to $d^1 \circ d^0 = 0$.

3. **Compiling Lean counterexample (`Papers/arxiv_2201_09401/BenchmarksAndErrata.lean`)**:
   - `Papers.arxiv_2201_09401.literalDefHochD1_comp_d0_ne_zero`: constructs `literalDefHochD1` (summing $0 \le i \le 1$) and proves `literalDefHochD1 matrixTwoIntMon B g ≠ 0` (and likewise for `-g`, corresponding to both signs of $d^0$) for `g = hochschildNatDiff matrixTwoIntMon B 0 (mat2ZUnitHom matE11)`, evaluating to `2 • matE11` (resp. `-(2 : ℤ) • matE11`) at `matE12 ⊗ₜ matE21`, while the repaired `hochschildNatDiff matrixTwoIntMon B 1 g = 0`.

4. **Amended definitions and theorems (`Papers/arxiv_2201_09401/LeftTensorPowers.lean`, `HochschildCochainComplex.lean`, `HochschildCosimplicial.lean`, `HochschildComparison.lean`)**:
   - `leftMulFin M k : Fin (k + 1) → (leftTensorPow M (k + 2) ⟶ leftTensorPow M (k + 1))` includes all $k + 1$ adjacent multiplications (index `0` as the front pair and `1, ..., k` via `α`), giving $n + 2$ coface maps `hochschildCoface M X n : Fin (n + 2) → ...` and `hochschildNatDiff M X n = ∑ i : Fin (n + 2), (-1)^i • hochschildCoface M X n i`, which satisfies `hochschildNatDiff_comp_hochschildNatDiff` and matches `alternatingCofaceMapComplex` (`hochschildCosimplicialComplexIso`).

---

### Note 3: Degree-`0` Coface Ordering in Definition 3.6 and Theorem 3.7

1. **Source location and text (`hochschild_bims_jul_rev_submission.tex`, Section 3, Definition 3.6, `lines 1561–1567`, and proof of Theorem 3.7, `lines 1650–1705`)**:
   - `lines 1564–1565` (`k = 0` in Definition 3.6):
     > $\delta^0(f) = M \xrightarrow{\lambda_M^{-1}} \mathbb{1} \otimes M \xrightarrow{f \otimes 1_M} X \otimes M \xrightarrow{\omega} X$
     > $\delta^1(f) = M \xrightarrow{\rho_M^{-1}} M \otimes \mathbb{1} \xrightarrow{1_M \otimes f} M \otimes X \xrightarrow{\nu} X$.
   - Meanwhile, for $k > 0$, $\delta^0$ uses the left action $\nu$ and the top coface uses the right action $\omega$, while $\sigma^0$ inserts $\eta$ on the left (`lines 1604–1607`). (In `lines 1650–1702`, the proof of $\delta^1 \delta^0 = \delta^0 \delta^0$ also uses $\mu$ as $\delta^1$ and $\omega$ as $\delta^0$ at $k = 1$, contrary to `lines 1571–1580`.)

2. **Note**:
   - With $\delta^0$ at $k = 0$ set to right action $\omega$ and $\delta^1$ at $k = 0$ set to left action $\nu$ (while keeping $\delta^0$ = left action, $\delta^1$ = multiplication $\mu$, $\delta^2$ = right action at $k = 1$, and $\sigma^0$ = left unit insertion), the cosimplicial identities $\delta^1 \delta^0 = \delta^0 \delta^0$, $\delta^2 \delta^0 = \delta^0 \delta^1$, and $\sigma^0 \delta^2 = \delta^1 \sigma^0$ all fail whenever left and right actions differ.
   - Concretely, in $\mathrm{Mod}_{\mathbb{Z}}$ (`ModuleCat.{0} ℤ`), let $M = \mathbb{Z} \times \mathbb{Z}$ and let $X = \mathbb{Z}$ be the $M$-bimodule with left action $(a, b) \cdot x = a x$ and right action $x \cdot (a, b) = b x$. On $f = \mathrm{id}_{\mathbb{Z}} : \mathbb{Z} \to \mathbb{Z}$ evaluated at $(0, 1) \otimes (0, 1)$, $(\delta^1 \delta^0_{\mathrm{swap}}(f))((0, 1), (0, 1)) = 1 \ne 0 = (\delta^0 \delta^0_{\mathrm{swap}}(f))((0, 1), (0, 1))$ and $(\delta^2 \delta^0_{\mathrm{swap}}(f))((0, 1), (0, 1)) = 1 \ne 0 = (\delta^0 \delta^1_{\mathrm{swap}}(f))((0, 1), (0, 1))$; on $g(a, b) = a$ at $(0, 1)$, $(\sigma^0 \delta^2(g))(0, 1) = 1 \ne 0 = (\delta^1_{\mathrm{swap}} \sigma^0(g))(0, 1)$.
   - Likewise, ordering $d^0$ in Definition 2.5 (`lines 1386–1387`) as right-minus-left produces $-(\delta^0 - \delta^1)$ rather than $\delta^0 - \delta^1$ as stated in Theorem 3.8 (`line 1717`) once $\delta^0, \delta^1$ at $k = 0$ are aligned.

3. **Compiling Lean counterexample (`Papers/arxiv_2201_09401/BenchmarksAndErrata.lean`)**:
   - `Papers.arxiv_2201_09401.prodIntBimod_swapped_deg0_coface_fails_cosimplicial`: exhibits `prodIntMon` and `prodIntSwitchBimod`, giving a counterexample to all three identities for `swappedDeg0Coface0` / `swappedDeg0Coface1` while verifying the corresponding true identities on `hochschildCosimplicialObject prodIntMon prodIntSwitchBimod`.

4. **Amended definitions and theorems (`Papers/arxiv_2201_09401/HochschildCochainComplex.lean`, `HochschildCosimplicial.lean`, `HochschildComparison.lean`)**:
   - Aligning degree-$0$ cofaces as $\delta^0(f) = \nu \circ (1_M \otimes f) \circ \rho_M^{-1}$ (left action) and $\delta^1(f) = \omega \circ (f \otimes 1_M) \circ \lambda_M^{-1}$ (right action) and setting $d^0 = \delta^0 - \delta^1$ makes all six cosimplicial identities hold across all degrees (`hochschildCosimplicialObject`) and makes Theorem 3.8 hold on the nose (`hochschildCosimplicialComplexIso`).

---

### Note 4: Composition Order in the Third Cosimplicial Identity (Proposition 3.4)

1. **Source location and text (`hochschild_bims_jul_rev_submission.tex`, Section 3, Proposition 3.4, `line 1542`)**:
   - `lines 1538–1543`:
     $$\sigma^j \delta^i = \begin{cases} \delta^i \sigma^{j-1} & \text{if } i < j \\ 1 & \text{if } i = j \text{ or } i = j + 1 \\ \sigma^{i-1} \delta^j & \text{if } i > j + 1. \end{cases}$$

2. **Note**:
   - In the simplex category $\mathbf{\Delta}$, the corresponding relation between face maps $\epsilon_i : [k - 1] \to [k]$ and degeneracy maps $\zeta_j : [k] \to [k - 1]$ for $i > j + 1$ is $\zeta_j \circ \epsilon_i = \epsilon_{i-1} \circ \zeta_j$. Because a cosimplicial object $A : \mathbf{\Delta} \to \mathscr{K}$ is a covariant functor, the induced identity is $\sigma^j \delta^i = \delta^{i-1} \sigma^j$, not $\sigma^{i-1} \delta^j$.
   - In $\mathbf{\Delta}$ itself at $k = 1$, $j = 0$, $i = 2$, $(\zeta_0 \circ \epsilon_2)(0) = 0 \ne 1 = (\zeta_1 \circ \epsilon_0)(0)$. On the Hochschild cosimplicial object of the commutative ring $M = \mathbb{Z} \times \mathbb{Z}$ (with regular bimodule $B$), at $k = 2$, $j = 0$, $i = 3$, applying $\sigma^0 \delta^3$ vs $\sigma^2 \delta^0$ to $f((a, b), (c, d)) = (a d, 0)$ at $((0, 1), (1, 0))$ gives $(1, 0) \ne (0, 0)$ (and at $k = 1$, $j = 0$, $i = 2$ on $M_2(\mathbb{Z})$, applying $\sigma^0 \delta^2$ vs $\sigma^1 \delta^0$ to $m \mapsto m E_{12}$ at $E_{21}$ has $(0, 0)$-entry $1 \ne 0$).

3. **Compiling Lean counterexamples (`Papers/arxiv_2201_09401/CosimplicialPresentations.lean`, `BenchmarksAndErrata.lean`)**:
   - `Papers.arxiv_2201_09401.Simplex.delta_two_comp_sigma_zero_ne`: proves `SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) ≠ SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)`.
   - `Papers.arxiv_2201_09401.prodInt_cosimplicial_third_identity_swapped_ne`: proves `A.δ (3 : Fin 4) ≫ A.σ (0 : Fin 3) ≠ A.δ (0 : Fin 4) ≫ A.σ (2 : Fin 3)` and `A.σ (0 : Fin 2) ≫ A.δ (2 : Fin 3) ≠ A.σ (1 : Fin 2) ≫ A.δ (0 : Fin 3)` on `hochschildCosimplicialObject prodIntMon (_root_.Bimod.regular prodIntMon)`.
   - `Papers.arxiv_2201_09401.prodIntSwitchBimod_cosimplicial_third_identity_swapped_ne` and `Papers.arxiv_2201_09401.matrixTwoInt_cosimplicial_third_identity_swapped_ne`: degree-`1` counterexamples on `prodIntSwitchBimod` and `matrixTwoIntMon`.

4. **Amended theorem (`Papers/arxiv_2201_09401/CosimplicialPresentations.lean`, `HochschildCosimplicial.lean`)**:
   - Replacing $\sigma^{i-1} \delta^j$ with $\delta^{i-1} \sigma^j$ for $i > j + 1$ (`CategoryTheory.CosimplicialObject.δ_comp_σ_of_gt`, `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_comp_codegeneracy_of_gt`) gives the exact necessary and sufficient cosimplicial identities (`Cosimplicial.cosimplicialIdentities`, `Cosimplicial.ofIdentities`, `hochschildCosimplicialObject`).

## Source & Attribution

- **Title**: *Hochschild Cohomology, Monoid Objects and Monoidal Categories*
- **Author(s)**: Magnus Hellstrøm-Finnsen
- **Copyright**: Copyright © 2022 Magnus Hellstrøm-Finnsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09401 (`arXiv:2201.09401v1`); DOI: https://doi.org/10.1007/s41980-020-00443-0; Bull. Iran. Math. Soc. (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, conventions, remarks, propositions, and theorems in Sections 1–3 (`lines 870–1722`) of `hochschild_bims_jul_rev_submission.tex`. (Note: `%`-commented draft lines in the source file outside compiled TeX are excluded.)
- **Statement discrepancies and repairs**: Four localized mathematical discrepancies in Sections 2–3 (missing `MonoidalPreadditive` whiskering additivity, omitted front-pair multiplication and off-by-one summation bound in Definition 2.5/Definition 3.6, swapped degree-`0` coface maps in Definition 3.6, and reversed composition order in the third cosimplicial identity for $i > j + 1$ in Proposition 3.4) are documented in `## Formalization Notes`, shown not to hold as stated via counterexample on genuine Mathlib categories and rings, and proved in amended form.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`MonoidAndBimoduleObjects.lean`](Papers/arxiv_2201_09401/MonoidAndBimoduleObjects.lean) | Section 1: Mac Lane coherence (`FreeMonoidalCategory`), monoid/module/bimodule objects (`MonObj`, `ModObj`, `RightModObj`, `RightMod`, `Bimod`), Proposition 1.8 (3D prism commutativity and full-embedding characterization of `Bimod`), and `Matrix (Fin 2) (Fin 2) ℤ` instantiation in `ModuleCat ℤ`. |
| [`LeftTensorPowers.lean`](Papers/arxiv_2201_09401/LeftTensorPowers.lean) | Section 2 tensor conventions: left-associated tensor powers `leftTensorPow`, comparison `leftTensorPowIsoRight` with `TauCeti.tensorPow`, left-factor splitting `splitLeftAssoc` ($\alpha^1$), adjacent multiplications `leftMulFin`, unit insertions `insertUnitFin`, and all monoidal coherence / simplicial-style identities. |
| [`HochschildCochainComplex.lean`](Papers/arxiv_2201_09401/HochschildCochainComplex.lean) | Section 2: `ℤ`-graded Hochschild cochain complex `hochschildCochainComplex`, coface operators `hochschildCoface`, alternating differentials `hochschildNatDiff` ($d^2 = 0$), Hochschild cohomology `hochschildCohomology` and explicit quotient realization, quasi-centre `quasiCentreIsoKer`, and bimodule functoriality. |
| [`CosimplicialPresentations.lean`](Papers/arxiv_2201_09401/CosimplicialPresentations.lean) | Section 3 preliminaries: linear-quiver path-category model `Simplex.LinearQuiver`, piecewise face/degeneracy characterizations, necessity & sufficiency of cosimplicial identities (`Cosimplicial.ofIdentities`, `Cosimplicial.natTransOfDeltaSigma`, `Cosimplicial.isoOfComponents`), and `Simplex` counterexample to the reversed third identity. |
| [`HochschildCosimplicial.lean`](Papers/arxiv_2201_09401/HochschildCosimplicial.lean) | Section 3: Hochschild cosimplicial terms, coface/codegeneracy homomorphisms, proofs of all six cosimplicial identities, construction of `hochschildCosimplicialObject` in `AddCommGrpCat`, and functoriality `hochschildCosimplicialFunctor`. |
| [`HochschildComparison.lean`](Papers/arxiv_2201_09401/HochschildComparison.lean) | Section 3 (Theorem 3.8): identification of the zero-extended alternating coface map complex `hochschildCosimplicialComplex` with `hochschildCochainComplex` (`hochschildCosimplicialComplexIso`, naturality `hochschildCosimplicialComplexNatIso`, and induced cohomology isomorphisms). |
| [`BenchmarksAndErrata.lean`](Papers/arxiv_2201_09401/BenchmarksAndErrata.lean) | Non-degenerate `ModuleCat ℤ` benchmarks (`matrixTwoIntQuasiCentreIsoInt` computing $\mathrm{HH}^0(M_2(\mathbb{Z}); M_2(\mathbb{Z})) \cong \mathbb{Z}$, degree-`1` coboundary witness `matrixTwoInt_deg1_coboundary_witness`) and compiling counterexamples for all four formalization notes. |

## Source Correspondence Table

All declarations reside in `namespace Papers.arxiv_2201_09401` (with sub-namespaces `FreeMonoidalCategory`, `RightModObj`, `RightMod`, `Mod`, `Bimod`, `Simplex`, and `Cosimplicial`).

| Source item (`hochschild_bims_jul_rev_submission.tex`) | Lean declaration(s) in `Papers.arxiv_2201_09401` | Notes |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 (`lines 875–925`) | `CategoryTheory.MonoidalCategory` (Mathlib) | Ambient monoidal category $(\mathscr{K}, \otimes, \mathbb{1}, \alpha, \lambda, \rho)$. |
| Section 1, Remark 1.2 (`lines 927–930`) | `FreeMonoidalCategory.projectMapAux_eq`, `FreeMonoidalCategory.project_map_eq` | Natural coherence via thinness of `FreeMonoidalCategory`. |
| Section 1, Definition 1.3 & $\mathbf{MonObj}(\mathscr{K})$ (`lines 936–1007`) | `MonObj`, `IsMonHom`, `Mon` (Mathlib) | Monoid objects and morphisms in a monoidal category. |
| Section 1, modules & Definition 1.6 (`lines 1011–1105`) | `ModObj`, `IsModHom`, `Mod` (Mathlib); `RightModObj`, `IsRightModHom`, `RightMod`, `RightMod.equivBimodTrivial` | Left and right module objects and their categories. |
| Section 1, Definition 1.7 (`lines 1109–1137`) | `CategoryTheory.Bimod` (Mathlib), `Bimod.toLeftMod` (TauCeti), `Bimod.toRightMod` | $N$-$M$-bimodule objects and forgetful functors. |
| Section 1, Proposition 1.8 & $\mathbf{biModObj}(M)$ (`lines 1143–1203`) | `Bimod.homOfIsModHom`, `Bimod.homEquivLeftRightHom`, `Bimod.prism_comm_left_of_hom`, `Bimod.prism_comm_right_of_hom`, `Bimod.prism_comm_front_of_hom`, `Bimod.prism_comm_of_hom`, `Bimod.prism_comm_alt_of_hom`, `Bimod.homEquivModPair`, `Bimod.existsUnique_hom_of_mod_rightMod`, `Bimod.mem_range_toLeftMod_prod_toRightMod_map_iff` | Full 3D prism commutation proof and characterization of `Bimod M M` morphisms via left and right action preservation. |
| Section 2, $\mathbf{Ab}$-enrichment, cochain complexes, cohomology (`lines 1210–1263`) | `Preadditive`, `MonoidalPreadditive`, `CochainComplex AddCommGrpCat ℤ`, `HomologicalComplex.homology`, `ShortComplex.abHomologyIso` | `MonoidalPreadditive` required for group homomorphisms and $d^2 = 0$ (Note 1). |
| Section 2, Convention 2.4 & tuple operations (`lines 1272–1364`) | `leftTensorPow`, `leftTensorPowIsoRight`, `splitLeftAssoc`, `splitLeftAssocIter`, `leftMulFin`, `leftMulFin_zero_eq_whiskerRightPow`, `leftMulFin_succ_eq_whiskerRightPow` | Left-associated $k$-fold tensor power, $\alpha^1$, front-pair and inner-pair multiplications. |
| Section 2, Definition 2.5 (`lines 1367–1420`) | `hochschildObj`, `hochschildGroup`, `hochschildCoface`, `hochschildNatDiff`, `hochschildNatDiff_comp_hochschildNatDiff`, `hochschildNatCochainComplex`, `hochschildCochainComplex`, `hochschildCochainComplexIsoExtend` | Repaired with `MonoidalPreadditive`, aligned $k = 0$ maps, front-pair $\mu$, and $0 \le i \le k + 1$ sum (Formalization notes 1 & 2). |
| Section 2, Definition 2.6 & quasi-centre (`lines 1421–1431`) | `hochschildCohomology`, `hochschildCohomologyIsoQuotient`, `quasiCentre`, `quasiCentreIsoKer`, `mem_ker_hochschildNatDiff_zero_iff`, `matrixTwoIntQuasiCentreIsoInt` | $\mathrm{HH}^i(M; X) = \ker(d^i)/\mathrm{im}(d^{i-1})$ and $Z(X) = \mathrm{HH}^0(M; X) \cong \ker(d^0)$, with $\mathrm{HH}^0(M_2(\mathbb{Z}); M_2(\mathbb{Z})) \cong \mathbb{Z}$. |
| Section 3, Definition 3.1 & Remark 3.2 (`lines 1475–1489`) | `SimplexCategory`, `CosimplicialObject`, `Simplex.LinearQuiver`, `Simplex.toPathCat`, `Simplex.toPathCatIsoToCat`, `Simplex.homEquivPathFunctor` | Simplex category and free path-category realization on linear quivers. |
| Section 3, Definition 3.3 (`lines 1497–1514`) | `Simplex.δ_toOrderHom_apply_lt`, `Simplex.δ_toOrderHom_apply_ge`, `Simplex.eq_δ_iff_injective_forall_ne`, `Simplex.σ_toOrderHom_apply_le`, `Simplex.σ_toOrderHom_apply_gt`, `Simplex.eq_σ_iff_surjective_exists_ne` | Face and degeneracy maps and their injective/surjective characterizations. |
| Section 3, Proposition 3.4 & Definition 3.5 (`lines 1522–1548`) | `Cosimplicial.cosimplicialIdentities`, `Cosimplicial.ofIdentities`, `Cosimplicial.natTransOfDeltaSigma`, `Cosimplicial.isoOfComponents`, `Cosimplicial.ofIdentitiesIso`, `Simplex.delta_two_comp_sigma_zero_ne` | Necessity, sufficiency, and uniqueness of cosimplicial presentations, with repaired third identity $\sigma^j \delta^i = \delta^{i-1} \sigma^j$ ($i > j + 1$, Note 4). |
| Section 3, Definition 3.6 & Theorem 3.7 (`lines 1552–1705`) | `hochschildCosimplicialTerm`, `hochschildCosimplicialCoface`, `hochschildCosimplicialCodegeneracy`, `hochschildCosimplicial_deg0_delta0_comp_delta1`, `hochschildCosimplicialCoface_comp_coface`, `hochschildCosimplicialCodegeneracy_comp_codegeneracy`, `hochschildCosimplicialCoface_comp_codegeneracy_*`, `hochschildCosimplicialObject`, `hochschildCosimplicialFunctor` | All six cosimplicial identities proved in full generality; repaired `MonoidalPreadditive`, aligned $k = 0$ cofaces, and $0 \le i \le k + 1$ coface indexing (Formalization notes 1, 2, 3). |
| Section 3, Theorem 3.8 (`lines 1709–1722`) | `hochschildCosimplicialCoface_eq_hochschildCoface`, `alternatingCofaceMapComplex_hochschildCosimplicialObject_d_zero`, `alternatingCofaceMapComplex_hochschildCosimplicialObject_d`, `hochschildAlternatingNatIso`, `hochschildCosimplicialComplex`, `hochschildCosimplicialComplexIso`, `hochschildCosimplicialComplexNatIso`, `hochschildCosimplicialCohomologyIso`, `hochschildAlternatingNatHomologyIso` | Canonical isomorphism between the zero-extended alternating coface map complex of `hochschildCosimplicialObject` and `hochschildCochainComplex`, plus induced cohomology isomorphisms. |
