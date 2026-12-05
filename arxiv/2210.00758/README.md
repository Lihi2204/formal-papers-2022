# Reflections on Existential Types (`arXiv:2210.00758`)

Lean 4 formalization of Jonathan Sterling, *"Reflections on existential types"*
(`arXiv:2210.00758`, 2022), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2210_00758`.

## Source & Attribution

- **Title**: *Reflections on existential types*
- **Author(s)**: Jonathan Sterling
- **Copyright**: Copyright © 2022 Jonathan Sterling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00758 (`arXiv:2210.00758`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The formalization covers every mathematical definition, construction, lemma, fact, and corollary in
`main.tex` (Sections 2.1–2.4.1, 3.1–3.2, 4.1–4.2, and the Appendix).
Subsections 2.4.2–2.4.6 (expository ML, OCaml, MoscowML, and 1ML programming examples and
comparison tables) and Sections 4.3–4.4 (prose survey of synthetic guarded domain theory and
higher-order store models, containing no formal theorem environments) are expository and not
formalized as Lean theorems.

Upstream dependencies reused directly:
- `CslibFrontier.Languages.CombinatoryLogic.PartialCombinatoryAlgebra` (`Cslib.PartialCombinatoryAlgebra`,
  `Term`, `ap`, combinatory completeness `sk_complete`)
- `CslibFrontier.Languages.CombinatoryLogic.KleeneFirstModel` (`kleeneOne`, Kleene's first PCA on `ℕ`)
- `Mathlib.CategoryTheory.Category.Basic`, `Mathlib.CategoryTheory.Equivalence`,
  `Mathlib.CategoryTheory.Endofunctor.Algebra`, `Mathlib.CategoryTheory.Limits.Shapes.Terminal`
- `Mathlib.Computability.PartrecCode` (`Nat.Partrec.Code`, `evaln`, `Primrec`, `Nat.rfindOpt`)

## Module Structure

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2210_00758.lean` | All | Public re-export umbrella |
| `Papers/arxiv_2210_00758/ReflectiveSubuniverse.lean` | §§2.1–2.4.1, §3.1 | Propositions, sets, contractibility, fibers, embeddings, equivalences, universes, reflections, reflective subuniverses, idempotent monad laws, essential modality, derived existential & universal types |
| `Papers/arxiv_2210_00758/Impredicativity.lean` | §3.2, §4.1, App. | Universal types, Awodey–Frey–Speight proof (Appendix Lemma 28), universal types vs. reflectivity lemma, Reynolds (1984) classical obstruction, `propSubuniverse` witness |
| `Papers/arxiv_2210_00758/PCACombinators.lean` | §4.1–4.2 support | Multi-argument abstractions `lam₁`–`lam₄`, `const`, `comp`, `pair`, `fst`, `snd`, `fixVal`, diagonal fixed points over any `PartialCombinatoryAlgebra` |
| `Papers/arxiv_2210_00758/Realizability.lean` | §4.1 | `PER P`, `Assembly P`, `ModestSet P`, equivalence `perEquivModest : PER P ≌ ModestSet P`, internal `Π`, `→`, `Σ`, `×`, `Eq`, equalizers, modesty closure |
| `Papers/arxiv_2210_00758/RealizabilityUniverses.lean` | §4.1 | Universes `V` (`universeOfAssemblies`) and `U` (`universeOfPERs`), internal Awodey–Frey–Speight equivalence, Fact 22, Corollary 23, internal existential/universal types, `kleeneOne` non-degeneracy witness |
| `Papers/arxiv_2210_00758/RosoliniLifting.lean` | §4.2 | Rosolini dominance `Σ`, lifting monad `L` (`liftFunctor`), initial `L`-algebra `I`, terminal `L`-coalgebra `F`, Lambek inverses, canonical comparison `ι : I ⟶ F` |
| `Papers/arxiv_2210_00758/RosoliniCompleteness.lean` | §4.2 | Longley completeness (`CompleteData`, `IsComplete`, `isComplete_iff_isIso`) and well-completeness (`IsWellComplete`), completeness of `Σ` via computable truncation and `Nat.rfindOpt` dovetailing |
| `Papers/arxiv_2210_00758/SyntheticDomainTheory.lean` | §4.2 | Closure of completeness under isomorphisms, equalizers, products, uniform `Π`, and `L`-algebras; `U_wc` (`universeOfWellCompletePERs`); Fact 25; Corollary 26; strict inclusion witness `Σ ∈ U_wc ⊊ U` (`I ∉ U_wc`) |

## Paper-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2210_00758`.

### Sections 2 & 3: Reflective Subuniverses and Impredicativity

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 Reflective subuniverse as idempotent monad (`337–462`) | `ReflectiveSubuniverse.{mod,eta,bind,bind_eta,mod_ext,map,mu,mu_eta,mu_map_eta,mu_assoc,muEquiv,mu_natural}`, `IsEssentiallyModal`, `isEssentiallyModal_{iff_mem,pi,prod,arrow,of_retract}`, `mem_eq_of_mem` |
| §2.2 Existential types in a small reflective subuniverse (`487–690`) | `ReflectiveSubuniverse.{exType,pack,unpack,unpack_pack,ex_ext}`; internal realizability `asmExType`, `asmPack`, `asmUnpack`, `asmUnpack_pack`, `asmEx_ext` |
| §2.3 & §2.4.1 Universal types & quantification over modules (`692–975`) | `ReflectiveSubuniverse.{allType,tlam,tapp,tapp_tlam,all_ext}`; internal realizability `asmAllType`, `asmTlam`, `asmTapp`, `asmTapp_tlam` |
| §3.1 Def. Propositions & sets (`1205–1211`) | `IsProp`, `IsSet`, `isSet_all`, `isProp_iff_subsingleton`, `isProp_iff` |
| §3.1 Def. Contractibility (`1213–1219`) | `IsContr`, `isContrEquivUnique`, `IsContr.isProp`, `isProp_isContr` |
| §3.1 Def. Fibers (`1221–1227`) | `Fiber` |
| §3.1 Def. Embeddings & equivalences (`1229–1235`) | `IsEmbedding`, `IsEquiv`, `isEmbedding_iff_injective`, `IsEquiv.toEquiv`, `isEquivOfEquiv`, `isProp_isEquiv`, `nonempty_isEquiv_iff_bijective` |
| §3.1 Def. Universes (`1244–1250`) | `Universe` |
| §3.1 Def. Closure under a type (`1257–1266`) | `ClosedUnder`, `ClosedUnder.ofEquiv`, `Universe.closedUnder_el` |
| §3.1 Def. Reflection of a type (`1271–1287`) | `precomp`, `Reflection`, `Reflects`, `reflection_unique_iso`, `ClosedUnder.reflection` |
| §3.1 Def. Subuniverses (`1306–1313`) | `Subuniverse`, `Subuniverse.toUniverse`, `Subuniverse.mem_iff_closedUnder` |
| §3.1 Def. Reflective subuniverse (`1318–1323`) | `Subuniverse.IsReflective`, `ReflectiveSubuniverse` |
| §3.2 Def. Universal types (`1378–1383`) | `HasUniversalTypes`, `AsmHasUniversalTypes` |
| §3.2 Lemma: Universal types vs. reflectivity (`1414–1420`) | `hasUniversalTypes_of_isReflective`, `hasUniversalTypes_iff_isReflective_of_closedUnderSigma`, `hasUniversalTypes_iff_isReflective`, `asm_hasUniversalTypes_iff_isReflective` |
| Appendix Lemma 28 (`1724–1729`) | `WildReflection`, `IsNatural`, `ActualReflection`, `actualReflection_toReflection`, `reflects_of_fun_closed`, `asm_reflects_of_universal_and_equalizer` |

### Section 4: Concrete Models of First-Class Modules

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §4.1 Reynolds's obstruction in classical sets (`1446–1452`) | `reynolds_subsingleton` |
| §4.1 Assumption: PCA (`1472–1479`) | `Cslib.PartialCombinatoryAlgebra` (upstream `CslibFrontier`), `kleeneOne` |
| §4.1 Def. Partial equivalence relation (`1486–1494`) | `PER`, `PER.Hom`, `instCategoryPER` |
| §4.1 Def. Assembly (`1500–1509`) | `Assembly`, `Tracks`, `AsmHom`, `instCategoryAssembly`, `AsmIso` |
| §4.1 Def. Modest set & equivalence `PER ≃ Mod` (`1511–1525`) | `IsModest`, `modestSet`, `perOfModest`, `ModestSet`, `perEquivModest` |
| §4.1 Construction: Universe `V` of assemblies (`1526–1534`) | `universeOfAssemblies` |
| §4.1 Construction: Universe `U` of PERs (`1536–1543`) | `universeOfPERs` |
| §4.1 Fact 22: `U ∈ V`, `U ⊆ V`, universal types (`1546–1552`) | `universeOfPERs_mem_assemblies`, `universeOfPERs_sub_assemblies`, `universeOfPERs_hasUniversalTypes` |
| §4.1 Corollary 23: `U` is reflective in `V` (`1554–1560`) | `universeOfPERs_closedUnderEq`, `universeOfPERs_closedUnderEqualizers`, `universeOfPERs_isReflective` |
| §4.2 Rosolini dominance `Σ`, lifting `L`, `I`, `F`, `ι : I ⟶ F` (`1570–1597`) | `rosoliniSigma`, `rosoliniExists`, `liftAsm`, `liftFunctor`, `liftEta`, `liftMu`, `initAlg`, `initAlgObj`, `initAlg_isInitial`, `finalCoalg`, `finalCoalgObj`, `finalCoalg_isTerminal`, `iota`, `iota_algebra_comm`, `iota_coalgebra_comm`, `iota_eq_initial_to_final`, `iota_eq_final_from_initial` |
| §4.2 Def. Completeness & well-completeness (Longley 1995, `1598–1604`) | `CompleteData`, `IsComplete`, `isComplete_iff_isIso`, `IsWellComplete`, `rosoliniSigma_completeData`, `rosoliniSigma_isComplete`, `rosoliniSigma_isWellComplete` |
| §4.2 Fact 25: `U_wc ⊆ U` is reflective in `U` and closed under `L` (`1608–1613`) | `universeOfWellCompletePERs`, `universeOfWellCompletePERs_sub_PERs`, `universeOfWellCompletePERs_hasUniversalTypes`, `universeOfWellCompletePERs_closedUnderEqualizers`, `universeOfWellCompletePERs_isReflective_in_PERs`, `universeOfWellCompletePERs_closedUnderLift` |
| §4.2 Corollary 26: `U_wc ∈ V` is a small reflective subuniverse of `V` (`1615–1620`) | `universeOfWellCompletePERs_mem_assemblies`, `asm_reflection_comp`, `universeOfWellCompletePERs_isReflective` |
| Non-vacuity & non-degeneracy witnesses | `propSubuniverse_isReflective_and_hasUniversalTypes`, `kleeneOne_realizability_nondegenerate`, `initAlg_not_isComplete`, `initAlg_not_isWellComplete`, `syntheticDomainTheory_nondegenerate` |

## Scope & Design Notes

- **Classical `Type u` vs. constructive realizability for universal types vs. reflectivity**: In
  classical `Type u`, Reynolds's theorem (`reynolds_subsingleton`, discussed in Section 4.1 of the
  paper) implies that any small impredicative subuniverse consists solely of subsingletons. The
  formalization therefore provides both (1) the paper's constructive Awodey–Frey–Speight proof in
  `Type u` (`reflects_of_fun_closed`, `hasUniversalTypes_iff_isReflective_of_closedUnderSigma`) and
  its literal `Type u` equivalence (`hasUniversalTypes_iff_isReflective`), and (2) the full
  internal Awodey–Frey–Speight equivalence inside `Assembly P`
  (`asm_reflects_of_universal_and_equalizer`, `asm_hasUniversalTypes_iff_isReflective`), where
  non-subsingleton impredicative reflective subuniverses (`universeOfPERs` and
  `universeOfWellCompletePERs`) exist.
- **Concrete PCA for Section 4.2**: Following Section 4.2 of the paper, the Rosolini dominance `Σ`,
  lifting monad `L`, initial `L`-algebra `I`, terminal `L`-coalgebra `F`, and universe `U_wc` of
  well-complete PERs are constructed over Kleene's first model `kleeneOne` (`ℕ` with partial
  recursive application), reusing `CslibFrontier.Languages.CombinatoryLogic.KleeneFirstModel` and
  `Mathlib.Computability.PartrecCode`.
