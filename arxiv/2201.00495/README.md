# *let (rec) insertion without Effects, Lights or Magic* (`arXiv:2201.00495`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of the denotational semantics of code generation, memoizing let-insertion,
and mutually recursive let-rec-insertion from Oleg Kiselyov and Jeremy Yallop (2022), verified
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *let (rec) insertion without Effects, Lights or Magic*
- **Author(s)**: Oleg Kiselyov, Jeremy Yallop
- **Copyright**: Copyright © 2022 Oleg Kiselyov, Jeremy Yallop (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00495 (`arXiv:2201.00495v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization develops the full domain-theoretic semantics of Kiselyov and Yallop's `Base`
and `Codec` calculi in `namespace Papers.arxiv_2201_00495`:

- **Syntax & Typing (`Syntax.lean`)**: Böhm-tree path locations `Loc`, object/generated names
  `Name`, Church-style `TypedBase` and `TypedCodec`, AST pretty-printing `BaseExpr.pretty`,
  α-equivalence instantiating `Cslib.HasAlphaEquiv`, and closed well-scoped encodings of all 15
  examples in the paper.
- **Domain Theory & Virtual Bindings (`Domain.lean`, `VirtualBindings.lean`, `VMap.lean`,
  `RecursiveDomain.lean`)**: Pointed ω-CPOs (`Lifted α`, finite-domain maps `DMap α β`, flat
  domains `Flat α ≃o Part α`), preordered virtual-binding equivalence classes (`VClass`, `VTable`,
  `VMap`) with `addb`, `merge`, and topological linearization verified against
  `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`, Scott's inverse-limit solution
  `dynCodeIso : DynCodeVal K D ≃o Lifted (D × VMap K D (DynCodeVal K D))`, and fixed-point
  canonicalization `canon`.
- **Two-Stage Semantics (`BaseSemantics.lean`, `BaseSemanticsS.lean`, `StageTarget.lean`,
  `StageTargetR.lean`, `CodecSemantics.lean`)**: Compositional `R` (execution) and `S` (both AST
  and Fig. 3(d) string, proved commuting via `evalBaseStr_eq_pretty`) semantics for `Base`,
  parametric `StageTarget` with `targetS` and `targetR`, and full `Codec` semantics with
  `let locus`, `genlet`, `let rec locus`, and `genletrec`.
- **Metatheory (`Metatheory.lean`)**: Logical-relation conservativity of `Codec` over `Base`
  (`meaningCodec_toCodec_rel`, `meaningCodec_toCodec_int`, `meaningCodec_toCodec_bool`), alias and
  virtual-name elimination (`bindS_eliminates_all_names`, `bindRecS_eliminates_all_names`),
  let-hoisting soundness (`mkLetR_hoist_lam_sound`), evaluation-order independence of independent
  let-insertions (`bindR_swap_independent`), and joint non-vacuity witnesses.
- **Tagless-Final & MetaOCaml Interface (`TaglessFinal.lean`)**: Appendix A signatures (`BaseSym`,
  `CodecSym`, `baseSymR`, `baseSymS`, `codecSym`) and §4 MetaOCaml combinators (`metaWithLocus`,
  `metaWithLocusRec`, `metaMkGenLet`, `codecSack`).
- **Worked Examples (`Examples.lean`, `ExamplesClgib.lean`, `ExamplesAck.lean`)**: Exact `S` and
  `R` evaluations of `clet`/`glet`, `ct1`, `csq`, `cgib5`, `clgib5`, `clgib5Extruded` (scope
  extrusion), the §3.1 duplication warm-up and four-stage trace (`v₂, v₄, v₆, v₅`), `cack2`, and
  `sack 2`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2201_00495.lean](Papers/arxiv_2201_00495/) | Root re-export umbrella |
| [Syntax.lean](Papers/arxiv_2201_00495/Syntax.lean) | Locations, names, `Base`/`Codec` syntax, typing, `Cslib.HasAlphaEquiv`, all examples |
| [Domain.lean](Papers/arxiv_2201_00495/Domain.lean) | `Lifted α`, finite-domain `DMap α β`, ω-CPO structure and continuity |
| [VirtualBindings.lean](Papers/arxiv_2201_00495/VirtualBindings.lean) | `VClass`, `VTable`, `addb`, `merge`, `VTable.orderedKeys_isTopologicalOrder` |
| [VMap.lean](Papers/arxiv_2201_00495/VMap.lean) | Locus-indexed virtual-binding maps `VMap`, `lookupOrEmpty`, `VMap.merge`, continuity |
| [RecursiveDomain.lean](Papers/arxiv_2201_00495/RecursiveDomain.lean) | Inverse-limit `DynCodeVal`, `dynCodeIso`, fixed-point `canon`, `canon_output_isCanonical` |
| [BaseSemantics.lean](Papers/arxiv_2201_00495/BaseSemantics.lean) | Flat domains, Kleene fixed points, `R` semantics of `Base`, `bindR`/`bindRecR` |
| [BaseSemanticsS.lean](Papers/arxiv_2201_00495/BaseSemanticsS.lean) | `S` (AST & Fig. 3(d) string) semantics of `Base`, `evalBaseStr_eq_pretty`, `Base` examples |
| [StageTarget.lean](Papers/arxiv_2201_00495/StageTarget.lean) | Shared continuity lemmas, `StageTarget` interface, `targetS` |
| [StageTargetR.lean](Papers/arxiv_2201_00495/StageTargetR.lean) | `targetR` instance with continuity of `bindTable` and `bindRecTable` |
| [CodecSemantics.lean](Papers/arxiv_2201_00495/CodecSemantics.lean) | Full `Codec` semantics (`evalCodec`, `meaningCodecR`, `meaningCodecS`) |
| [LiteralFig3.lean](Papers/arxiv_2201_00495/LiteralFig3.lean) | Literal Fig. 3(c) definition-site `ℓ` semantics and `codecNestedCapture` counterexample |
| [LiteralFig3Counterexamples.lean](Papers/arxiv_2201_00495/LiteralFig3Counterexamples.lean) | Literal Fig. 3(c) counterexamples on `codecClgib5` and `codecCack2` |
| [Metatheory.lean](Papers/arxiv_2201_00495/Metatheory.lean) | Conservativity, alias elimination, hoisting, order independence, non-vacuity witnesses |
| [TaglessFinal.lean](Papers/arxiv_2201_00495/TaglessFinal.lean) | Appendix A `BaseSym`/`CodecSym` interpreters and §4 MetaOCaml combinators / `codecSack` |
| [Examples.lean](Papers/arxiv_2201_00495/Examples.lean) | §1 `clet`/`glet`, §2.2 `ct1`/`csq`/`cgib5`, §3.1 duplication warm-up and trace |
| [ExamplesClgib.lean](Papers/arxiv_2201_00495/ExamplesClgib.lean) | §3 `clgib5` (`M_R^R = M_R[gib5]`, 5-let `S` AST) and §3.1 `clgib5Extruded` |
| [ExamplesAck.lean](Papers/arxiv_2201_00495/ExamplesAck.lean) | §3.2 `cack2` and §4 `sack 2` (`M_R^S` α-equivalence & `M_R^R = M_R[ack2]`) |

## Formalization Notes

### 1. Call-Site vs. Definition-Site Location Passing in `mklam_R` (`main.tex:530-534`, Fig. 3(c))

In Fig. 3(c) of `arXiv:2201.00495` (`main.tex:530-534`), the `R`-semantics of lambda abstraction
and application is written using the definition-site location `ℓ`:
`mklam_R v d = λρ ℓ. λx. d ρ[v ↦ x] (1 :: ℓ)` and
`mkapp_R d₁ d₂ = λρ ℓ. (d₁ ρ (1 :: ℓ)) (d₂ ρ (2 :: ℓ))`.
While `Base` expressions are location-independent (`evalBaseR_locIndep`), once Fig. 3(c) is reused
as the stage-0 evaluator for `Codec` (§2.2, `main.tex:585-626`), any generator function invoked
more than once — including recursive generators such as `clgib5` and `cack2` and higher-order
combinators — evaluates its body at the exact same definition-site location `ℓ` across distinct
calls, causing generated `fnC`/`genlet`/`genletrec` names to collide:

- **Variable capture in pure `Codec`**: In `LiteralFig3.lean`, `literalFig3_nestedCapture_S_capture`
  and `literalFig3_nestedCapture_R_counterexample` prove under standard Lean axioms that the
  well-scoped closed `Codec` term
  `let f = λg. fnC a. g a in f (λx. (f (λy. x +% y)) @ cint 2)` generates
  `λn. (λn. n + n) 2` with identical binder `n` and evaluates under `R` at `x = 1` to `4 ≠ 3`.
- **Incorrect `R`-meaning on `clgib5` (`main.tex:704`)**: In `LiteralFig3Counterexamples.lean`,
  `literalFig3_clgib5_R_counterexample` proves under standard Lean axioms that under literal
  Fig. 3(c) location passing, every recursive call to `loop` in `clgib5` generates the same two
  `genlet` variable names for `n - 1` and `n - 2`; consequently `M_R^{R,lit}[clgib5] 1 0 = 6`,
  whereas `M_R[gib5] 1 0 = 3` (`6 ≠ 3`).
- **Primary binder collision on `cack2` (`main.tex:1029-1045`)**: In
  `LiteralFig3Counterexamples.lean`, `literalFig3_cack2_name_collision` proves under standard Lean
  axioms that under literal Fig. 3(c) location passing, the canonicalized virtual-binding table of
  `cack2` assigns the identical primary binder name `Name.loc [1, 2, 3, 1, 1, 1, 1]` to both memo
  key `1` and memo key `0`.

**Repair adopted in `CodecSemantics.lean`**: Passing the call-site location `ℓ'` into function
values — i.e., `T_C[t₁ → t₂] = T_C[t₁] →𝒄 Loc → T_C[t₂]`,
`mklam_C v d ρ ℓ x ℓ' = d ρ[v ↦ x] (1 :: ℓ')`, and
`mkapp_C d₁ d₂ ρ ℓ = (d₁ ρ (1 :: ℓ)) (d₂ ρ (2 :: ℓ)) (3 :: ℓ)` (the standard Böhm-tree fresh-name
discipline, matching Appendix A's `lam`/`app` structure) — restores unique fresh names across all
recursive and higher-order invocations. Under this repair, every claim in the paper holds in full
(`meaningCodecR_clgib5`, `meaningCodecS_clgib5`, `meaningCodecR_cack2`, `meaningCodecS_cack2`,
`meaningCodecR_sack2`, `meaningCodecS_sack2`, and all metatheorems).

### 2. Minor Notation Clarifications

- **`subst n n̄ d` (`main.tex:867-868`)**: The paper writes `subst n n̄ d = λρ ℓ. d ρ[n' → n | n' ∈ n̄] ℓ`. Under `S` semantics (`EnvS = Nom ↣ Nom`), this maps each alias `n' ∈ n̄` to the primary name `n` (`substEnvS`). Under `R` semantics (`EnvR = Nom ↣ ValR`), values live in `ValR` rather than `Nom`, so each alias `n' ∈ n̄` is bound to `ρ(n)` (`substEnvR`), preserving semantic equivalence with `subst_S`.
- **Alias preservation in `merge` (`main.tex:872-876`)**: The prose describes `merge ν₁ ν₂` as adding the bindings of `ν₂` to `ν₁` via `addb`. Because `addb` takes a single name `n` whereas a `VClass` in `ν₂` already carries an alias set `n̄`, `VTable.mergeTable` folds via `VTable.addClass` so that all accumulated aliases from `ν₂` are preserved and merged into the target equivalence class.
- **Simultaneous alias substitution in `let rec locus` (`main.tex:1137-1144`)**: For mutually recursive bindings emitted as a single `let rec` block (`bindRecR`, `bindRecS`), alias substitution for all classes in the locus table is applied simultaneously across all right-hand sides and the body so mutually recursive calls resolve to primary binder names regardless of declaration order.
- **Typo in `cack2` (`main.tex:1033`)**: Line 1033 prints `cif (n =% _cint 0)` with a leading underscore before `cint`; we formalize this as `cint 0` in `codecCack2`.

## Coverage Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| §1 `clet` vs `glet` (`main.tex:176-200`) | `Papers.arxiv_2201_00495.meaningCodec_introClet_and_glet` | Closed `Codec` expressions `codecIntroClet`, `codecIntroGlet` with empty contexts; no extra hypotheses. | Both produce α-equivalent target ASTs matching L184 and L198 and identical `R` denotations `x ↦ x + 3`, `⊥ ↦ ⊥`. | `TypedCodec`, `meaningCodecS`, `meaningCodecR`, `BaseExpr.AlphaEquiv` (`Cslib.HasAlphaEquiv`). | Unconditional on standard Lean axioms; checks both finite values and `⊥`. | `FAITHFUL` |
| §1 Remark: evaluation-order independence (`main.tex:245-261`) | `Papers.arxiv_2201_00495.bindR_swap_independent`, `Papers.arxiv_2201_00495.mkLetR_hoist_lam_sound` | Disjointness of virtual names/aliases (`n₁ ≠ n₂`, alias disjointness) and environment independence `DR.EnvIndepOn` on the swapped/hoisted binding; witnessed non-vacuously by `metatheory_nonvacuity_witness`. | Swapping independent materialized `bindR` bindings preserves `R`-denotation; hoisting `let` across `λ` preserves `R`-denotation. | `bindR`, `mkLetR`, `mkLamR`, `DR.EnvIndepOn`, `evalBaseR_envIndepOn_of_disjoint`. | Joint non-vacuity proved on concrete non-trivial `Base` expressions in `metatheory_nonvacuity_witness`; no smuggled binders. | `FAITHFUL` |
| §2 Fig. 1–2 `Base` & `Codec` syntax/typing (`main.tex:314-366`) | `Papers.arxiv_2201_00495.BaseTy`, `CodecTy`, `BaseExpr`, `TypedBase`, `TypedCodec`, `base_examples_wellScoped`, `codec_examples_wellScoped` | Church-style well-typed terms with explicit scoping predicate `WellScoped` on all 15 paper examples. | Captures every `Base` and `Codec` form (`var`, literals, ops, `lam`, `app`, `ite`, `let`, `letRec`, `c*`, `letLocus`, `genlet`, `letRecLocus`, `genletrec`) and α-equivalence (`BaseExpr.alphaEquiv_equivalence`). | `Cslib.HasAlphaEquiv`, `Finset`, `Loc`, `Name`. | Canonical `Cslib.HasAlphaEquiv` reuse; well-scopedness verified for all paper examples. | `FAITHFUL` |
| §2.1 Fig. 3 `Base` `R` & `S` semantics (`main.tex:426-577`) | `Papers.arxiv_2201_00495.evalBaseR`, `meaningBaseR`, `evalBaseS`, `meaningBaseS`, `evalBaseStr`, `evalBaseStr_eq_pretty`, `evalBaseR_locIndep`, `evalBaseS_locIndep`, `meaningBaseR_t1`, `meaningBaseR_sq`, `meaningBaseR_gib5`, `meaningBaseR_ack2` | Well-typed `TypedBase` expressions evaluated in pointed ω-CPOs (`Flat α ≃o Part α`, `ContinuousHom`). | Compositional `R` and `S` semantics; Fig. 3(d) string semantics commutes with AST `S` semantics via `BaseExpr.pretty`; `Base` semantics is location-independent; exact denotations for `t1`, `sq`, `gib5`, `ack2`. | Mathlib `OmegaCompletePartialOrder`, `ContinuousHom`, `Part`, `kleeneFix`. | Genuine Scott-domain carriers (no finite stubs); `ack2` verified on `n ≥ 0`, `n < 0`, and `⊥`. | `FAITHFUL` |
| §2.2 Fig. 3(c) `Codec` location passing (`main.tex:530-534`, `578-626`) | `Papers.arxiv_2201_00495.evalCodec`, `meaningCodecR`, `meaningCodecS`, `literalFig3_nestedCapture_S_capture`, `literalFig3_nestedCapture_R_counterexample`, `literalFig3_clgib5_R_counterexample`, `literalFig3_cack2_name_collision` | Closed `Codec` terms evaluated under literal Fig. 3(c) definition-site `ℓ` (`LiteralFig3.lean`) vs. repaired call-site Böhm-tree `ℓ'` (`CodecSemantics.lean`). | Literal definition-site `ℓ` causes capture on `codecNestedCapture` (`4 ≠ 3`), wrong result on `clgib5` (`6 ≠ 3`), and binder collision on `cack2`; call-site `ℓ'` repairs all three while preserving all paper theorems. | `StageTarget`, `targetR`, `targetS`, `evalCodec`, `evalCodecLit`. | All three counterexamples compiled under standard Lean axioms; sharp repair validated on all examples and metatheory. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| §2.2 `Codec` conservativity & examples `ct1`, `csq`, `cgib5` (`main.tex:628-657`) | `Papers.arxiv_2201_00495.meaningCodec_toCodec_rel`, `meaningCodec_toCodec_int`, `meaningCodec_toCodec_bool`, `meaningCodec_ct1`, `meaningCodec_csq`, `meaningCodec_cgib5` | Arbitrary well-typed `TypedBase` terms embedded via `TypedBase.toCodec`; concrete generators `codecCt1`, `codecCsq`, `codecCgib5`. | Logical-relation agreement between `evalBaseR` and `evalCodec` on `Base` fragments; exact `S` ASTs (including unrolled `cgib5` L651) and full extensional `R` equalities `meaningCodecR codecCgib5 = meaningBaseR baseGib5`. | `RelBaseCodec`, `TypedBase.toCodec`, `meaningCodecR`, `meaningCodecS`. | Logical relation closed under `⊥` and `ωSup`; `cgib5` checked on all `Flat ℤ` inputs including `⊥`. | `FAITHFUL` |
| §3 `clgib5` & §3.1 scope extrusion `clgib5Extruded` (`main.tex:673-712`, `1000-1002`) | `Papers.arxiv_2201_00495.meaningCodecR_clgib5`, `meaningCodecS_clgib5`, `meaningCodec_clgib5Extruded` | Closed generators `codecClgib5` and `codecClgib5Extruded` with no extra hypotheses. | `M_R^R[clgib5] = M_R[gib5]` on all `Flat ℤ` inputs; `M_R^S[clgib5]` produces the exact 5-let sharing AST (L707–709); moving `let locus` above `fnC y` leaves `Name.loc [1, 1] ∈ e.fv` under `S` and evaluates to `⊥` under `R`. | `evalCodec`, `VTable`, `bindR`, `bindS`, `BaseExpr.fv`. | Full extensional equality including `⊥`; verifies both syntactic free variable and semantic `⊥` for scope extrusion. | `FAITHFUL` |
| §3.1 Virtual bindings, topological ordering, alias elimination, and duplication trace (`main.tex:714-995`) | `Papers.arxiv_2201_00495.VTable`, `VTable.addb`, `VTable.mergeTable`, `VTable.orderedKeys_isTopologicalOrder`, `bindS_eliminates_all_names`, `bindRecS_eliminates_all_names`, `meaningCodec_dupNoGenlet`, `meaningCodec_dupWithGenlet` | Acyclic preordered finite `VTable`; concrete duplication terms `codecDupNoGenlet`, `codecDupWithGenlet`. | `orderedKeys` is a topological order (`Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`); `bindS` and `bindRecS` eliminate all bound primary/alias names; exact pretty-printed strings, all four trace relations `v₂, v₄, v₆, v₅` (L932–972), and `M_R^R = 14`. | `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`, `VTable`, `VMap`, `bindS`, `bindRecS`. | Canonical `CslibFrontier` topological-order bridge; non-vacuity proved in `metatheory_nonvacuity_witness`. | `FAITHFUL` |
| §3.2 Recursive code domain, `canon`, and `cack2` (`main.tex:1006-1145`) | `Papers.arxiv_2201_00495.dynCodeIso`, `canon`, `canon_eq`, `canon_of_isCanonical`, `canon_step_of_inr`, `canon_step_of_inr_bot`, `canon_output_isCanonical`, `meaningCodecS_cack2`, `meaningCodecR_cack2` | Recursive domain equation `D_X × VMap` solved by inverse limit `DynCodeVal`; closed generator `codecCack2`. | Exact order isomorphism `dynCodeIso`, ω-Scott-continuous `canon` always outputting canonical tables, `M_R^S[cack2]` α-equivalent to L1042–1044 `ackExpectedAST`, and `M_R^R[cack2] = M_R[ack2]` on all `Flat ℤ` inputs. | `DynCodeVal`, `dynCodeIso`, `canon`, `bindRecR`, `bindRecS`, `meaningBaseR_ack2`. | Genuine Scott inverse-limit construction (no axioms); `M_R^R[cack2]` verified for `n ≥ 0`, `n < 0`, and `⊥`. | `FAITHFUL` |
| §4 MetaOCaml interface & `sack 2` (`main.tex:1146-1215`) | `Papers.arxiv_2201_00495.metaWithLocus`, `metaWithLocusRec`, `metaMkGenLet`, `codecSack`, `codecSack_wellScoped`, `meaningCodecS_sack2`, `meaningCodecR_sack2` | Key-polymorphic `metaMkGenLet` with `encode : K → MemoKey`; closed generator `codecSack 2`. | `M_R^S[sack 2]` produces an AST α-equivalent to `M_R^S[cack2]` (L1208) and `M_R^R[sack 2] = M_R[ack2]` on all `Flat ℤ` inputs. | `codecSack`, `canon`, `bindRecR`, `bindRecS`, `meaningCodecS_cack2`, `meaningBaseR_ack2`. | Direct α-equivalence bridge via `BaseExpr.alphaEquiv_equivalence` and full `R` extensionality. | `FAITHFUL` |
| Appendix A Figs. 4–5 Tagless-final signatures (`main.tex:1281-1379`) | `Papers.arxiv_2201_00495.BaseSym`, `CodecSym`, `CodecSym.toBaseSym`, `baseSymR`, `baseSymS`, `codecSym`, `taglessFinal_witness` | Parametric representation `repr : Ty → Type u` for `BaseSym` and `CodecSym`. | Faithful Lean 4 encodings of Figs. 4–5 with `R`, `S`, and `Codec` interpreters and concrete evaluation witnesses on `t1` and `sq`. | `DR`, `DS`, `DC`, `StageTarget`, `mk*R`, `mk*S`, `mk*C`. | Universe-polymorphic `BaseSym`/`CodecSym` structures with concrete compiled witnesses in `taglessFinal_witness`. | `FAITHFUL` |

## Verification

All 17 submodules and the umbrella module build cleanly with `--wfail`, zero `sorry`, and only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe module-system 'Papers.arxiv_2201_00495'
lake exe axioms --module 'Papers.arxiv_2201_00495'
lake exe runLinter --no-build
```
