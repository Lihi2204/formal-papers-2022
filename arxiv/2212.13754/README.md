# Verification of C++ Programs with VeriFast (`arXiv:2212.13754`)

## Source & Attribution

- **Title**: *Verification of C++ Programs with VeriFast*
- **Author(s)**: Niels Mommen, Bart Jacobs
- **Copyright**: Copyright © 2022 Niels Mommen, Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13754 (`arXiv:2212.13754`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the separation-logic symbolic execution model, proof obligations,
and prose verification invariants described in Sections 2–7 of Niels Mommen and Bart Jacobs,
*Verification of C++ Programs with VeriFast* (`arXiv:2212.13754`,
`main.tex`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`
finitely supported maps (`Chunk →₀ ℚ≥0`) for fractional-permission symbolic heaps, `Mathlib`
relation closures (`Relation.ReflTransGen`, `Relation.TransGen`) for class derivation, and
`Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`) for multi-step symbolic execution traces.

All declarations live inside `namespace Papers.arxiv_2212_13754` and are exported through
`Papers/arxiv_2212_13754.lean`.

## Module Structure

| Module | Sections (`main.tex`) | Scope |
| :--- | :--- | :--- |
| `Papers/arxiv_2212_13754/Defs.lean` | §§2–6 (`L63–254`) | `Addr`, `TypeInfo`/`typeid`, `ClassHierarchy`, `Chunk`, `SymHeap := Chunk →₀ ℚ≥0`, `ConsumeRel`, separation-logic `Assertion` laws |
| `Papers/arxiv_2212_13754/BasicFeatures.lean` | §§2–3 (`L63–110`) | Lvalue references, `malloc`/`free` vs. `new`/`delete`, non-static member functions, field initialization, delegating constructors, double-`delete` prevention |
| `Papers/arxiv_2212_13754/Inheritance.lean` | §4 (`L112–159`) | Subobject localization, `DerivationPath` upcasts, diamond ambiguity & disambiguation, `bases_constructed` guard, 4-step inheritance ctor/dtor balance |
| `Papers/arxiv_2212_13754/VirtualMethods.lean` | §5 (`L161–226`) | `vtype` opacity & open/close along paths, 5-step polymorphic ctor/dtor LTS, sibling-branch virtual-call isolation, 4-step behavioural subtyping soundness |
| `Papers/arxiv_2212_13754/InstancePredicates.lean` | §§6–7 (`L228–263`) | Instance predicate desugaring, `thisType` consistency under `OverridesAllPolyBases`, base-pointer `delete` rejection, multi-base virtual dtor obstruction, 4-class diamond witness |
| `Papers/arxiv_2212_13754.lean` | Umbrella | Public re-export of all five modules |

## Upstream Libraries Used

- **`Mathlib.Data.Finsupp.Defs`, `Mathlib.Data.Finsupp.Order`, `Mathlib.Data.NNRat.Defs`**: fractional-permission symbolic heaps `SymHeap := Chunk →₀ ℚ≥0` with pointwise separating conjunction `+` and empty heap `0`.
- **`Mathlib.Logic.Relation`**: `Relation.ReflTransGen` and `Relation.TransGen` for C++ derivation relations (`DerivesFrom`, `StrictDerivesFrom`).
- **`Cslib.Foundations.Semantics.LTS.Basic`**: `Cslib.LTS` and `Cslib.LTS.MTr` for multi-step symbolic execution transition systems (`basicHeapLTS`, `inhLTS`, `vtypeLTS`, `polyLTS`).

## Section-by-Section Correspondence

| Source location (`main.tex`) | Prose rule / claim | Lean declaration(s) (`Papers.arxiv_2212_13754.*`) |
| :--- | :--- | :--- |
| §2 (`L66`) | Lvalue references evaluate to target address; implicit dereference and `&r` pointer equivalence | `LValueRef`, `addrOfRef_eq_evalRefAsAddr`, `lvalueToRvalue_iff_ptr_field` |
| §2 (`L69`) | `new`/`delete` use `new_block` while `malloc`/`free` use `malloc_block`; non-interchangeable | `basicHeapLTS`, `new_cannot_free`, `malloc_cannot_delete` |
| §3 (`L73–79`) | Field chunks in declaration order; non-static `this ≠ 0` guard and zero-leak postcondition check | `flatFieldsHeap`, `memberCall_rejects_null`, `memberCall_zero_leak` |
| §3.1 (`L85–94`) | Initializer-list precedence over default member initializers; delegating constructors | `selectFieldInit`, `selectFieldInit_initList`, `selectFieldInit_default`, `delegatingCtor_empty_body` |
| §3.2 (`L102–110`) | Reverse-order field destruction; no explicit stack dtor; `delete` prevents double destruction | `ctor_dtor_fields_roundtrip`, `stack_explicit_dtor_disallowed`, `delete_prevents_double_destruction`, `basicFeatures_witness` |
| §4.1 (`L116–124`) | Subobject `field_ptr` offsets `≥ 0` and upcasts along derivation paths | `DerivationPath`, `derivationPath_nonempty_iff_derivesFrom`, `upcast_unique_addr` |
| §4.2 (`L126–130`) | Diamond multiple inheritance yields distinct `A`-subobjects, ambiguous implicit upcast, explicit disambiguation | `DiamondSpec`, `diamond_subobjAddr_ne`, `diamond_implicit_upcast_ambiguous`, `diamond_explicit_cast_disambiguates` |
| §4.3 (`L132–159`) | `S_bases_constructed` absent during base construction; 4-step inheritance ctor/dtor balance | `inheritanceFootprint`, `inhLTS`, `basesConstructed_absent_during_base_ctors`, `inheritance_ctor_dtor_balanced` |
| §5.1 (`L162–173`) | Unique `typeid`, opaque vs. openable `S_vtype`, recursive opening along derivation paths for virtual calls | `typeid_injective`, `vtypeLTS`, `openVtype_opaque_rejected`, `open_close_vtype_roundtrip`, `openVtype_along_path`, `virtualCallGuard_of_openVtype_along_path` |
| §5.2 (`L174–214`) | 5-step polymorphic ctor/dtor; step (1a) & step (3)/(5a) prevent sibling-branch virtual-call UB; exact balance | `polyLTS`, `poly_ctor_sibling_vtype_absent`, `poly_ctor_body_enables_base_vcalls`, `poly_dtor_derived_and_sibling_vtype_absent`, `poly_ctor_dtor_balanced` |
| §5.3 (`L216–226`) | 4-step behavioural subtyping check ensures contract refinement; extra field precondition causes violation | `BehavSubtypingCheck`, `behavSubtyping_sound_partial`, `behavSubtyping_sound_total`, `behavSubtyping_trans`, `behavSubtyping_violation_extra_field` |
| §6 (`L228–254`) | Instance predicate `std::type_info` indexing, polymorphic sugar, `thisType` consistency under mandatory overriding, subtyping restoration | `evalInstPredUnindexed_nonPoly`, `evalInstPredUnindexed_poly`, `instPred_distinct_class_index`, `thisType_callSite_eq_callee_of_overridesAll`, `thisType_mismatch_without_override`, `behavSubtyping_restored_with_instPred` |
| §7 (`L261–263`) | Heap `delete` through a base pointer rejected; multi-polymorphic-base virtual destructor obstruction | `delete_via_base_pointer_rejected`, `multi_poly_base_virtual_dtor_obstruction`, `diamond_polymorphic_hierarchy_witness` |

## Formalization Notes

1. **Prose specification scope (`arXiv:2212.13754`):** The source report `main.tex` describes VeriFast's C++ proof obligations and symbolic execution steps in prose without numbered theorem, lemma, or formal inference-rule environments. This formalization mechanizes the symbolic-heap rules, verification checklists, and explicit prose safety and limitation statements of §§2–7 verbatim on fractional-permission heaps (`Chunk →₀ ℚ≥0`) and `Cslib.LTS` transition systems.
2. **Unstaged C++ code listings (`main.tex:168, 181, 223, 232, 250`):** Five external listing files referenced via `\lstinputlisting` (`vtype_pred.cpp`, `virtual_mem_call_ub.cpp`, `behavioral_subtyping_invalid.cpp`, `instance_pred_simple.cpp`, and `inst_pred_beh_subt.cpp`) are absent from the staged source directory. Accordingly, `vtypeBody` models the prose definition of `S_vtype` in `main.tex:168–170`, and the behavioural-subtyping violation (`behavSubtyping_violation_extra_field`), instance-predicate restoration (`behavSubtyping_restored_with_instPred`), and diamond witness (`diamondHierarchy`) follow the corresponding prose explanations (`main.tex:130, 184, 226, 237–253`).
3. **Minor indexing and wording clarifications (`main.tex:85, 168`):**
   - At `main.tex:168`, the text states *"In case class `S` has at least one polymorphic base, this predicate is defined as ... where $B_0,\dots,B_n$ are polymorphic direct base classes of `S` with $n > 0$."* Following the prose condition ("at least one polymorphic base"), `vtypeLTS` enables opening/closing `S_vtype` whenever `polyDirectBases H S ≠ []` (one or more polymorphic direct bases), and keeps `S_vtype` opaque when `polyDirectBases H S = []`.
   - At `main.tex:85` (within §3.1 *Construction of objects*), the phrase *"prior to executing the destructor's body"* refers to the constructor's body (confirmed by step 2 at `main.tex:91`), and is formalized accordingly.
