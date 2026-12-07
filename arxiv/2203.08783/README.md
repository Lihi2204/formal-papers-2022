# $2$-Categories from a Gray Perspective (`arXiv:2203.08783v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, `module` system) of Edward Morehouse, *"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783v1`, math.CT, 2022).

## Source & Attribution

- **Title**: *$2$-Categories from a Gray Perspective*
- **Author(s)**: Edward Morehouse
- **Copyright**: Copyright © 2022 Edward Morehouse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08783 (`arXiv:2203.08783`, `arXiv:2203.08783v1`); arXiv math.CT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled mathematical definitions, constructions, lemmas, propositions, theorems, and examples across Sections 1–6 of `arXiv:2203.08783v1` (pinned to the latest non-withdrawn version `v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Prose / Uncompiled Sections:** Section 7 (`content/parts/conclusion.tex`) is a prose literature survey and acknowledgement with no new formal definitions or theorems. The `%`-commented draft lines at `content/parts/cones.tex:734-805` are excluded from the compiled PDF.

## Formalization Notes

- **Subscript Repair in the Displayed Yang–Baxter Equation (`content/parts/gray_categories.tex:1665`, `arXiv:2203.08783v1`):**
  In the displayed algebraic Yang–Baxter equation of Section 2 (`gray_categories.tex:1660–1679`), for $1$-cells $f, f' : A \to B$, $g, g' : B \to D$, $h, h' : D \to E$ and $2$-cells $\alpha : f \Rightarrow f'$, $\beta : g \Rightarrow g'$, $\gamma : h \Rightarrow h'$, the second left-hand factor is printed with subscript $g$ instead of $g'$ in the middle interchanger $\chi_{\alpha, g, \gamma}$ (whereas the accompanying surface diagram on `gray_categories.tex:1682–1728` correctly labels the post-$\beta$ sheet boundary as $g'$). When $g \neq g'$, the printed middle factor has a $1$-cell and $2$-cell boundary mismatch with its neighbors:
  1. **1-cell boundary mismatch:** `Papers.arxiv_2203_08783.yang_baxter_erratum_1cell_mismatch` (`StrictNaturality.lean`) exhibits explicit $1$-cells in `TwoCat` (`TwoCat.sepG ≠ TwoCat.sepG'`) where `(𝟙 TwoCat.walkArrowTwoCat ≫ TwoCat.sepG') ≫ 𝟙 TwoCat.walkCellTwoCat ≠ 𝟙 TwoCat.walkArrowTwoCat ≫ (TwoCat.sepG ≫ 𝟙 TwoCat.walkCellTwoCat)`.
  2. **2-cell boundary mismatch:** `Papers.arxiv_2203_08783.yang_baxter_erratum_2cell_mismatch` (`StrictNaturality.lean`) exhibits explicit data (`TwoCat.sepF`, `TwoCat.sepF'`, `TwoCat.sepG`, `TwoCat.sepG'`, `TwoCat.sepAlpha`, `TwoCat.sepBeta`) in `TwoCat` whose $1$-cell associativity holds strictly yet the $2$-cell codomain of the first left-hand factor is strictly unequal (`≠`) to the $2$-cell domain of the literal middle factor.
  3. **Sharp repair:** Replacing $g$ by $g'$ in the second left-hand factor yields $\chi_{\alpha, g', \gamma}$ (`interchange α (g' ◁₂ γ)`), aligning every boundary with the surface diagram (`gray_categories.tex:1682–1728`); the full Yang–Baxter coherence equation is proved in any `OplaxGrayCategory` as `Papers.arxiv_2203_08783.repaired_yang_baxter` (via `CategoryTheory.OplaxGrayCategory.yang_baxter` in `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxGray`).

## Module Map

### Reusable Gray-Category Theory (`PaperLib`)

All reusable paper-independent modules live in `PaperLib/CategoryTheory/HigherDimensional/GrayCategory/` (`namespace CategoryTheory`):

- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.Sesquicategory` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/Sesquicategory.lean`): Sesquicategories, strict $2$-categories, and $2$-whiskering lemmas.
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.BoxCategory` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/BoxCategory.lean`): Box-categories (`BoxCategory`) and vertical/horizontal composition coherence.
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxGray` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/OplaxGray.lean`): Oplax Gray-categories, $3$-whiskering functors, oplax interchanger laws, and the Yang–Baxter coherence identity (`OplaxGrayCategory.yang_baxter`).
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.LaxGray` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/LaxGray.lean`): Lax Gray-categories, pseudo-Gray-categories, strict $3$-categories, and duality/flip constructions.
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoFunctor` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/TwoFunctor.lean`): Strict $2$-functors and the category `TwoCat` of small $2$-categories.
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxTwoTrans` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/OplaxTwoTrans.lean`): Oplax $2$-natural transformations, $2$-modifications, and horizontal/vertical composition.
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatGray` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/TwoCatGray.lean`): Oplax Gray-category structure on `TwoCat`.
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatPseudo` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/TwoCatPseudo.lean`): Pseudonatural $2$-transformations (`PseudoTwoTrans`) and the pseudo-transformation $2$-/$3$-cell Gray structure (`TwoCatPseudo`).
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatStrict` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/TwoCatStrict.lean`): Strict $2$-natural transformations (`StrictTwoTrans`) and strict $3$-cell structure (`TwoCatStrict`).
- `PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatLax` (`PaperLib/CategoryTheory/HigherDimensional/GrayCategory/TwoCatLax.lean`): Lax $2$-natural transformations (`LaxTwoTrans`), lax $2$-modifications, and the lax Gray-category `TwoCatLax`.

### Paper Formalization (`Papers/arxiv_2203_08783/`)

All paper declarations live strictly in `namespace Papers.arxiv_2203_08783` and are exported via `Papers/arxiv_2203_08783.lean` (`Papers.arxiv_2203_08783`):

- **Sections 1–2 (`strict_naturality.tex`, `gray_categories.tex`):**
  - `Papers.arxiv_2203_08783.StrictNaturality` (`Papers/arxiv_2203_08783/StrictNaturality.lean`): Strict naturality squares, global elements in `Cat`, surface/cube equivalences, crossing parity, vertical/horizontal triple crossings, horizontal $2$- and $3$-cell categories, middle-four exchange, oplax interchanger laws, Yang–Baxter subscript counterexamples (`yang_baxter_erratum_1cell_mismatch`, `yang_baxter_erratum_2cell_mismatch`) and repair (`repaired_yang_baxter`), and the 54-perturbation generalized interchanger theorem.
- **Section 3 (`diagram_semantics.tex`):**
  - `Papers.arxiv_2203_08783.OneComputads` (`Papers/arxiv_2203_08783/OneComputads.lean`): $0$- and $1$-computads (`Ctd₀`, `Ctd₁`), dot-diagram free categories (`diag₀`, `diag₁`), and adjunctions `diag₀ ⊣ forget₀` and `diag₁ ⊣ forget₁`.
  - `Papers.arxiv_2203_08783.SesquiComputads` (`Papers/arxiv_2203_08783/SesquiComputads.lean`) and `Papers.arxiv_2203_08783.FreeSesquicategory` (`Papers/arxiv_2203_08783/FreeSesquicategory.lean`): Sesquicomputads (`CtdSes`), ordered string-diagram free sesquicategories `FreeSesqui`, `coneSes`, `evalSes`, and `diagSes ⊣ forgetSes`.
  - `Papers.arxiv_2203_08783.TwoComputads` (`Papers/arxiv_2203_08783/TwoComputads.lean`): $2$-computads (`Ctd₂`), unordered string-diagram free $2$-categories `FreeTwoCat`, `cone₂`, `eval₂`, and `diag₂ ⊣ forget₂`.
  - `Papers.arxiv_2203_08783.GrayComputads` (`Papers/arxiv_2203_08783/GrayComputads.lean`), `Papers.arxiv_2203_08783.FreeGraySyntax` (`Papers/arxiv_2203_08783/FreeGraySyntax.lean`), `Papers.arxiv_2203_08783.ForgetGray` (`Papers/arxiv_2203_08783/ForgetGray.lean`), and `Papers.arxiv_2203_08783.FreeGrayCategory` (`Papers/arxiv_2203_08783/FreeGrayCategory.lean`): Gray-computads (`CtdGray`), separated surface-diagram syntax `FreeGray`, `forgetGray`, `coneGray`, `evalGray`, and `diagGray ⊣ forgetGray`.
- **Section 4 (`2-category_morphisms.tex`):**
  - `Papers.arxiv_2203_08783.GlobalElements` (`Papers/arxiv_2203_08783/GlobalElements.lean`): Global elements `TwoCat(1, C) ≅ C` and Gray-interchanger derivations of oplax, pseudo, and strict $2$-transformation and modification coherence laws.
- **Section 5 (`cones.tex`):**
  - `Papers.arxiv_2203_08783.TwoCones` (`Papers/arxiv_2203_08783/TwoCones.lean`), `Papers.arxiv_2203_08783.OplaxConeTwoCategory` (`Papers/arxiv_2203_08783/OplaxConeTwoCategory.lean`), and `Papers.arxiv_2203_08783.OplaxLimits` (`Papers/arxiv_2203_08783/OplaxLimits.lean`): $1$- and $2$-dimensional concentration functors (`conc₁`, `conc₂`), oplax/lax/pseudo/strict $2$-cones, $2$-categories `2Cone F` and factoring sub-$2$-category `2Cone^f F`, component factorizations, oplax limits (`IsOplaxLimit` via `Functor.IsEquivalence`), a concrete oplax limit in `Cat`, and the Clingman–Moser terminality separation.
- **Section 6 (`lax_functoriality.tex`):**
  - `Papers.arxiv_2203_08783.LaxFunctoriality` (`Papers/arxiv_2203_08783/LaxFunctoriality.lean`), `Papers.arxiv_2203_08783.StratifiedDiagrams` (`Papers/arxiv_2203_08783/StratifiedDiagrams.lean`), `Papers.arxiv_2203_08783.LaxTransformations` (`Papers/arxiv_2203_08783/LaxTransformations.lean`), `Papers.arxiv_2203_08783.FunctorBoxes` (`Papers/arxiv_2203_08783/FunctorBoxes.lean`), and `Papers.arxiv_2203_08783.CompositorSemantics` (`Papers/arxiv_2203_08783/CompositorSemantics.lean`): Lax/oplax/pseudo functors and comparitors, Bénabou's monad observation, non-composability of unstratified diagrams, $n$-ary comparitor tree coherence, $n$-stratum independent sliding, composition of lax functors, oplax transformations and modifications between lax functors, functor boxes with $4$-wire tree composition, five-level compositor idempotence `κ ≫ κ = κ`, and the unary oplax interchanger `θ^F`.
