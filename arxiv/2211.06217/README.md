# Under Lock and Key: A Proof System for a Multimodal Logic (`arXiv:2211.06217v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **G. A. Kavvos and Daniel Gratzer**, *Under Lock and Key: A Proof System for a Multimodal Logic*, `arXiv:2211.06217v2` (DOI: `10.1017/bsl.2023.14`).

## Formalization Notes

Authors: G. A. Kavvos and Daniel Gratzer (`arXiv:2211.06217v2`, DOI: `10.1017/bsl.2023.14`).

None.

## Source & Attribution

- **Title**: *Under Lock and Key: A Proof System for a Multimodal Logic*
- **Author(s)**: G. A. Kavvos, Daniel Gratzer
- **Copyright**: Copyright © 2022 G. A. Kavvos, Daniel Gratzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06217 (`arXiv:2211.06217v2`); DOI: https://doi.org/10.1017/bsl.2023.14; Published (`cs.LO`, DOI `10.1017/bsl.2023.14`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2211.06217v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, mode-theory construction, natural deduction rule, example derivation, lambda-calculus typing rule, metatheorem, and equational reduction in `arXiv:2211.06217v2` (`smtt.tex`, `rules.tex`, and `terms.tex`) is formalized and proved with zero `sorry`s.

## Mathematical Carriers & Conventions

- **Mode theories (Section 2)**: Mode theories are represented directly on Mathlib's strict bicategory carrier `[CategoryTheory.Bicategory.{w, v} M] [CategoryTheory.Bicategory.Strict M]` (`Mathlib.CategoryTheory.Bicategory.Strict.Basic`). Following Mathlib's diagram-order composition `≫`, a pair of modalities `ν : o ⟶ n` and `μ : n ⟶ m` composes as `ν ≫ μ : o ⟶ m` (writing the paper's `μ ∘ ν`), and contravariant lock accumulation satisfies `(Δ.lock μ).locks = μ ≫ Δ.locks` and `(Δ₁.append Δ₂).locks = Δ₂.locks ≫ Δ₁.locks`, matching `locks(Γ, 🔒_μ) = locks(Γ) ∘ μ` and `locks(Γ, Δ) = locks(Γ) ∘ locks(Δ)`.
- **Strict monoidal delooping and the walking comonad**: `PaperLib/CategoryTheory/Bicategory/WalkingMonad.lean` provides the strict monoidal typeclass `CategoryTheory.MonoidalCategory.Strict`, strictness of `CategoryTheory.MonoidalSingleObj` delooping (`CategoryTheory.MonoidalSingleObj.instStrict`), strictness of the augmented simplex category `AugmentedSimplexCategory` (`AugmentedSimplexCategory.instMonoidalStrict`), and the Schanuel–Street 2-categories `CategoryTheory.Bicategory.WalkingMonad` and `CategoryTheory.Bicategory.WalkingComonad` (modeling `M_S4` with non-equal 2-cells `counit ▷ box ≠ box ◁ counit : box² ⟶ box`).
- **Proof-term syntax and capture avoidance (Section 5)**:
  - The compiled type grammar includes `⊤` and `⊥` (`smtt.tex` lines 1468–1477), while the `unit` and `absurd` term rules in `terms.tex` are commented out for space; `PreTerm.unit` and `PreTerm.absurd` are included so Curry–Howard erasure (`curry_howard_iff`) covers the full connective set as stated in Subsection 5.1 (`smtt.tex` lines 1579–1583).
  - On raw named pre-terms (`PreTerm`), capture avoidance (`smtt.tex` lines 1568–1573) is tracked explicitly by `PreTerm.BoundVar` in `HasType.varWk` and `HasType.cut` (with sharpness counterexamples `not_hasType_varWk_self_lam` and `not_hasType_cut_without_capture_avoidance`), and eliminated up to nominal α-equivalence (`AlphaEq`) under `[Infinite TermVar]` in `HasType.varWk_alpha`, `HasType.cut_alpha`, `EqTm.exists_betaApp_alpha`, and `EqTm.exists_betaLet_alpha`.

## Module Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2211_06217` (with sub-namespace `MultimodalLogic`), re-exported by `Papers/arxiv_2211_06217.lean`:

| Module | Contents |
|:--- |:--- |
| `PaperLib/CategoryTheory/Bicategory/WalkingMonad.lean` | Reusable strict monoidal categories, strict single-object delooping, strictness of `AugmentedSimplexCategory`, and the Schanuel–Street walking monad / comonad 2-categories (`WalkingMonad`, `WalkingComonad`). |
| `Papers/arxiv_2211_06217/SyntaxAndContexts.lean` | Pre-formulas (`PreFormula`), abbreviations (`plainImp`, `neg`, `iff`), formula well-formedness (`PreFormula.IsWff`), pre-contexts (`PreContext`), context well-formedness (`PreContext.IsCx`, `PreContext.IsExt`), lock homomorphism (`PreContext.locks`), context equality (`EqCx`), and quotient contexts (`Ctx`). |
| `Papers/arxiv_2211_06217/NormalForms.lean` | Canonical context normal forms (`NormCtx`) and exact soundness/completeness of normalization (`eqCx_iff_normalize_eq`). |
| `Papers/arxiv_2211_06217/NaturalDeduction.lean` | Natural deduction system (`Derives`, `Ctx.Derives`) and structural metatheorems: weakening (`Derives.weakening`), exchange (`Derives.exchange`), lock weakening (`Derives.lock_weakening`), unreachable-mode strengthening (`Derives.strengthen_unreachable`), and modal cut (`Derives.cut`). |
| `Papers/arxiv_2211_06217/Examples.lean` | General modal theorems (`modal_k`, `modal_conj_iff`, `modal_id_iff`, `modal_comp_iff`, `modal_map`, `modal_horiz_map`) and concrete mode theories: `ModeK` (`ℕ` monoid), `WalkingComonad` (`S4` axioms `4` and `T`, coherence equations, and separation theorems `s4_box_comp_ne_box`, `s4_counit_whisker_ne`), `ModeK4Idem`, `ModeS4Idem`, multi-agent `DoxasticMode`, and 2-mode `IntClMode` / `DerivesIntCl` (`prov_lem_cl`, `iff_derives_at_intMode`, `mod_prov_iff_derives`). |
| `Papers/arxiv_2211_06217/TermContexts.lean` | Pre-types (`PreType`), named-variable pre-contexts (`TermPreContext`), erasure (`TermPreContext.erase`), variable freshness/disjointness (`MemVar`, `DisjointVars`, `NoDupVars`), `EqTermCx`, and quotient term contexts (`TermCtx`). |
| `Papers/arxiv_2211_06217/LambdaCalculus.lean` | Context variable lookup (`TermPreContext.VarIn`), proof pre-terms (`PreTerm`), bound variables (`PreTerm.BoundVar`), typing (`HasType`), variable weakening (`HasType.varWk`), sharpness (`not_hasType_varWk_self_lam`), exchange (`HasType.exch`), and closed modal term `modalUnitTerm`. |
| `Papers/arxiv_2211_06217/SubstitutionAndBeta.lean` | Partial/total key weakening (`tmKeyOpt`, `HasType.lockWk`, `tmKey`), lock unfusing (`HasType.unfuseLocks`), modal substitution and cut (`substOpt`, `HasType.cut`, `subst`), typed equational theory (`EqTm`), and directed `β`-reduction (`BetaStep`, `BetaStep.subject_reduction`, `modalUnitTerm_beta_var`, `modalLet_beta_var`). |
| `Papers/arxiv_2211_06217/CurryHoward.lean` | Curry–Howard erasure (`HasType.erase_derives`), context/derivation lifting (`Derives.exists_hasType`, `curry_howard_iff`), and 3-element Heyting consistency and non-provability of Excluded Middle (`not_derives_bot`, `not_hasType_bot`, `not_derives_lem`, `DerivesIntCl.not_bot`, `DerivesIntCl.not_lem_intMode`, `DerivesIntCl.not_mod_prov_lem_clMode`). |
| `Papers/arxiv_2211_06217/AlphaEquivalence.lean` | Capture-respecting renaming (`PreTerm.renameFree`), nominal α-equivalence (`AlphaEq`), bound-variable refreshment (`HasType.exists_alphaEq_fresh`), capture-free weakening, cut, and `β`-equations up to α-equivalence (`HasType.varWk_alpha`, `HasType.cut_alpha`, `EqTm.exists_betaApp_alpha`, `EqTm.exists_betaLet_alpha`), raw-syntax sharpness (`not_hasType_cut_without_capture_avoidance`), and direct recovery of the Section 3.5 metatheorems via erasure (`Derives.weakening_via_terms`, `Derives.exchange_via_terms`, `Derives.lock_weakening_via_terms`, `Derives.cut_via_terms`). |
