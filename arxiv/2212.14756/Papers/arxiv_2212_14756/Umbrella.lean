module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Almiñana, G. Pelaitay, W. Zuluaga, "On
   Heyting algebras with negative tense operators", arXiv:2212.14756,
   https://arxiv.org/abs/2212.14756. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14756.Defs
public import Papers.arxiv_2212_14756.CongruencesAndFilters
public import Papers.arxiv_2212_14756.AlgebraizationAndLDDT
public import Papers.arxiv_2212_14756.LocalDeduction
public import Papers.arxiv_2212_14756.TenseSpaces
public import Papers.arxiv_2212_14756.Duality

/-!
# On Heyting Algebras with Negative Tense Operators (`arXiv:2212.14756v1`)

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
F. Almiñana, G. Pelaitay, and W. Zuluaga, *On Heyting algebras with negative tense operators*
(`arXiv:2212.14756v1`).

## Module structure

- `Papers.«arxiv-2212.14756».Defs`: tense H-algebras (`TenseHeytingAlgebra`, GN-algebra equivalence,
  derived laws (T9)–(T14)), homomorphisms and `TenseHeytingCat`, extreme and relational examples,
  the 6-element non-Boolean algebra `Fig1`, and ideal/filter preimage lemmas.
- `Papers.«arxiv-2212.14756».CongruencesAndFilters`: `tenseHeytingLang`, Heyting and tense
  congruences, negative tense filters (`NegativeTenseFilter`), congruence lattice isomorphism,
  Hasimoto `[u]` / `[N]` operators, negative tense filter generation (`ntFilterGen`), and
  characterizations of subdirectly irreducible and simple tense H-algebras.
- `Papers.«arxiv-2212.14756».AlgebraizationAndLDDT`: equational variety `tenseHeytingVariety`,
  Hilbert calculus `ignCalculus`, Lindenbaum–Tarski algebra, and Blok–Pigozzi algebraizability of
  `IGN` (`ign_algebraizable`).
- `Papers.«arxiv-2212.14756».LocalDeduction`: free-algebra congruence characterization
  (`equationalConsequence_iff_mem_iSup_principal_vars`), parametrized LDDT for axiomatic extensions
  (`parametrized_lddt`), and LDDT (`ign_has_lddt`, `ignAxiomaticExtension_has_lddt`).
- `Papers.«arxiv-2212.14756».TenseSpaces`: tense H-spaces (`IsTenseHSpace`), tense H-morphisms
  (`TenseHHom`, `TenseHCat`), clopen upper-set separation and `(M1)`–`(M5)` characterizations, and
  the contravariant functor `tenseSpaceToAlg`.
- `Papers.«arxiv-2212.14756».Duality`: spectral relation `specRel`, relational composition and
  Kripke-style spectral representation lemmas, contravariant spectrum functor `tenseAlgToSpace`,
  spatial isomorphism `evalTenseHCatIso`, and categorical duality `tenseHeytingDuality`.

## Main declarations

- `arxiv_2212_14756_joint_nonvacuity`: cross-section consistency and separation witness linking
  `Fig1`, `extremeTenseHeytingAlgebra Bool`, `ign_algebraizable`, `ign_has_lddt`,
  `exists_boolAxiomaticExtension_separation`, and `tenseHeytingDuality`.
-/

public section

namespace Papers.arxiv_2212_14756

open CategoryTheory FirstOrder.Language

/-- Cross-section joint non-vacuity and separation theorem tying together all sections of
`arXiv:2212.14756v1`:
1. `IGN` is Blok–Pigozzi algebraizable by `tenseHeytingVariety` and has the local
   deduction-detachment property;
2. extending `IGN` by excluded middle yields an algebraizable logic with LDDT whose subvariety
   contains `extremeTenseHeytingAlgebra Bool` (which is simple) while excluding `Fig1`;
3. `Fig1` is a nontrivial non-Boolean tense H-algebra in `tenseHeytingVariety` whose negative
   universal operators `tenseF` / `tenseP` differ from `fun x ↦ (tenseG xᶜ)ᶜ` /
   `fun x ↦ (tenseH xᶜ)ᶜ`, and whose image under `tenseHeytingDuality` reconstructs an isomorphic
   copy of `Fig1`. -/
theorem arxiv_2212_14756_joint_nonvacuity :
    IsBlokPigozziAlgebraizable (MatrixLogic.SetFmlaProvable ignCalculus)
      tenseHeytingVariety.{0} tauTransformer rhoTransformer ∧
      HasLDDT (MatrixLogic.SetFmlaProvable ignCalculus) ∧
      (let Ax : Set Fmla := {fmlaSup (Term.var 0) (fmlaNeg (Term.var 0))};
        IsBlokPigozziAlgebraizable (MatrixLogic.SetFmlaProvable (ignAxiomaticExtension Ax))
          (tenseHeytingSubvariety.{0} Ax) tauTransformer rhoTransformer ∧
        HasLDDT (MatrixLogic.SetFmlaProvable (ignAxiomaticExtension Ax)) ∧
        (⟨Bool, @tenseHeytingStructure Bool (extremeTenseHeytingAlgebra Bool)⟩ :
            Bundled.{0} tenseHeytingLang.Structure) ∈ tenseHeytingSubvariety.{0} Ax ∧
        (⟨Fig1, tenseHeytingStructure Fig1⟩ :
            Bundled.{0} tenseHeytingLang.Structure) ∉ tenseHeytingSubvariety.{0} Ax) ∧
      (⟨Fig1, tenseHeytingStructure Fig1⟩ :
          Bundled.{0} tenseHeytingLang.Structure) ∈ tenseHeytingVariety.{0} ∧
      Fig1.b ⊔ Fig1.bᶜ ≠ ⊤ ∧
      ((TenseHeytingAlgebra.tenseG (Fig1.bᶜ))ᶜ ≠ TenseHeytingAlgebra.tenseF Fig1.b ∧
        (TenseHeytingAlgebra.tenseH (Fig1.bᶜ))ᶜ ≠ TenseHeytingAlgebra.tenseP Fig1.b) ∧
      Nonempty (TenseHeytingEquiv (TenseHeytingCat.of Fig1)
        (tenseHeytingDuality.{0}.inverse.obj
          (tenseHeytingDuality.{0}.functor.obj
            (Opposite.op (TenseHeytingCat.of Fig1)))).unop) := by
  refine ⟨ign_algebraizable.{0}, ign_has_lddt, exists_boolAxiomaticExtension_separation,
    bundled_mem_tenseHeytingVariety.{0} Fig1, Fig1.not_em,
    ⟨Fig1.tenseF_b_ne_compl_tenseG_compl.1 ▸ Fig1.tenseF_b_ne_compl_tenseG_compl.2,
     Fig1.tenseP_b_ne_compl_tenseH_compl.1 ▸ Fig1.tenseP_b_ne_compl_tenseH_compl.2⟩,
    ?_⟩
  rw [tenseHeytingDuality_functor, tenseHeytingDuality_inverse]
  exact ⟨TenseHeytingCat.Iso.toTenseHeytingEquiv
    (spectrumClopenTenseCatIso (Opposite.op (TenseHeytingCat.of Fig1))).unop.symm⟩

end Papers.arxiv_2212_14756
