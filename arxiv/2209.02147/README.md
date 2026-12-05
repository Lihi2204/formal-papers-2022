# Inferring Region Types via an Abstract Notion of Environment Transformation

Lean 4 (`v4.36.0`) formalization of **Inferring Region Types via an Abstract Notion of Environment Transformation** by Ulrich Schöpp and Chuangjie Xu (`arXiv:2209.02147v1`).

All definitions, theorems, worked examples, Appendix A & B constructions, and compiling counterexamples are proved `sorry`-free inside `namespace Papers.arxiv_2209_02147` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4.2's type inference algorithm is formalized both literally (to state and prove the compiling counterexamples noted in [Formalization Notes](#formalization-notes)) and with the minimal scope-safe and null-initialized repairs under which Theorem 3 (`typeInference_wellTyped` and `typeInference_sound`) holds unconditionally.

## Source & Attribution

- **Title**: *Inferring Region Types via an Abstract Notion of Environment Transformation*
- **Author(s)**: Ulrich Schöpp, Chuangjie Xu
- **Copyright**: Copyright © 2022 Ulrich Schöpp, Chuangjie Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02147 (`arXiv:2209.02147v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `CompleteLattice`, `OrderHom.lfp`, `Relation.ReflTransGen`, `Finset`, `Fintype`, and `Finite` lattice/order infrastructure.
- **`CslibFrontier`**: `CslibFrontier.Foundations.Order.FiniteFixedPoint` (`OrderHom.iterate_card_bot_eq_lfp`, `OrderHom.iterate_bot_le_lfp`) for finite-iteration stabilization of reachable-field computation (`AbstractTransformOps.lean`), abstract method-table fixed-point iteration (`TypeInference.lean`), and class-table field fixed-point iteration (`TypeInference.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2209_02147.lean` | Umbrella module re-exporting all 10 submodules |
| `Papers/arxiv_2209_02147/FieldGraph.lean` | Section 2.2 field graphs, path reachability, concatenation monoid, and Example 1 |
| `Papers/arxiv_2209_02147/AbstractTransform.lean` | Sections 3.1–3.2 typing environments, generalized access graphs, terms, and abstract transformations |
| `Papers/arxiv_2209_02147/AbstractTransformOps.lean` | Section 3.3 & Appendix A reachable fields, instantiation, substitution, composition, join, Theorems 1 & 2 |
| `Papers/arxiv_2209_02147/FeatherweightJava.lean` | Section 2.1 FJ syntax, program well-formedness, class typing, big-step semantics, and class soundness |
| `Papers/arxiv_2209_02147/RegionTypeSystem.lean` | Section 4.1 regions, class tables, Figure 2 region typing, and Beringer et al. region soundness |
| `Papers/arxiv_2209_02147/TypeInference.lean` | Section 4.2 literal & repaired type inference, finite termination, and Theorem 3 |
| `Papers/arxiv_2209_02147/Examples.lean` | Section 3.3 & Appendix A worked examples and sharpness witnesses for Theorems 1 & 2 |
| `Papers/arxiv_2209_02147/AppendixB.lean` | Appendix B worked program (`Node.last`, `Test.linear`, `Test.cyclic`) and Theorem 3 joint witness |
| `Papers/arxiv_2209_02147/CounterexamplesScope.lean` | Compiling counterexamples to literal `call`/`let` variable scoping and the `main.tex:829` proof sketch |
| `Papers/arxiv_2209_02147/CounterexamplesFields.lean` | Compiling counterexamples to `F₀ = ⊥` on uninitialized fields and class-filtered `Fld(r)` on downcasts |

## Formalized Results

All declarations live under `Papers.arxiv_2209_02147`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2.1: FJ syntax, programs, class typing, big-step semantics (`main.tex:298-335`) | `Expr`, `FJProgram`, `FJProgram.WellFormed`, `FJClassTypes`, `FJExprHasType`, `FJProgram.ClassWellTyped`, `Eval`, `fj_class_soundness` |
| Section 2.2: Field graphs & concatenation (`main.tex:336-383`) | `NonemptyFieldGraph`, `FieldGraph`, `FieldGraph.concat`, `FieldGraph.concat_assoc`, `FieldGraph.empty_concat`, `FieldGraph.concat_empty` |
| Section 2.2, Example 1 (`main.tex:345-370`) | `linkedListGraphs_example` |
| Section 3.1: Typing environments (`main.tex:436-462`) | `FieldEnv`, `Env` |
| Section 3.2: Atoms, terms, constraints, abstract transformations (`main.tex:464-540`) | `Base`, `Atom`, `NonemptyAtom`, `Term`, `AbstractTransform`, `AbstractTransform.empty`, `AbstractTransform.bot`, `AbstractTransform.join` |
| Section 3.3: Reachable fields (`main.tex:553-563`) | `reachableFields`, `reachableFields_eq_lfp`, `reachableFields_eq_iterate_card` |
| Section 3.3, Example 3 (`main.tex:567-579`) | `example_reachableFields_empty`, `example_reachableFields_edge` |
| Section 3.3: Instantiation of terms (`main.tex:583-598`) | `evalAtom`, `evalTerm` |
| Section 3.3, Example 4 (`main.tex:602-620`) | `example_inst_term_single`, `example_inst_term_path` |
| Section 3.3: Instantiation of abstract transformations (`main.tex:624-641`) | `phiStep`, `evalTransform`, `iterEvalTransform_eq_evalTransform` |
| Section 3.3, Example 5 & Fig. 1 (`main.tex:389-432, 529-540, 649-666`) | `example_fig1_comp`, `example_inst_trans` |
| Appendix A: Substitution, composition, join (`main.tex:861-976`) | `substAtom`, `substTerm`, `substConstrKeys`, `substConstr`, `AbstractTransform.comp`, `AbstractTransform.join` |
| **Theorem 1** (Composition of abstract transformations, `main.tex:670-673`) | `evalTransform_comp_le`, `AbstractTransform.comp_empty_right`, `AbstractTransform.comp_empty_left` (sharpness: `evalTransform_comp_strict_witness`) |
| **Theorem 2** (Join of abstract transformations, `main.tex:679-682`) | `evalTransform_join_le`, `AbstractTransform.join_comm`, `AbstractTransform.join_bot` (sharpness: `evalTransform_join_strict_witness`) |
| Section 4.1: Regions, class tables, Figure 2 type system (`main.tex:692-767`) | `Region`, `ClassTable`, `ClassTable.WellFormed`, `RegionHasType`, `FJProgram.RegionWellTyped` |
| Section 4.1: Region soundness (`[BGH:pointer, Theorem 1]`, `main.tex:769, 823`) | `region_type_soundness`, `region_type_soundness_call` |
| Section 4.2: Two-phase type inference & termination (`main.tex:771-814`) | `analyzeExpr`, `inferMethodTable`, `iterMethodTable_eq_inferMethodTable`, `inferClassTableField`, `iterClassTableField_eq_inferClassTableField`, `inferClassTable`, `inferClassTableZero`, `inferClassTableWithInit` |
| **Theorem 3** (Correctness of type inference, `main.tex:822-825`) | `typeInference_wellTyped`, `typeInference_sound`, `typeInference_wellTyped_zeroInit`, `typeInference_wellTyped_withInit` (joint witness: `theorem3_joint_witness`) |
| Appendix B (`main.tex:979-1072`) | `appendixBProg_wellFormed`, `appendixBProg_classWellTyped`, `appendixB_inferMethodTable`, `appendixB_last_methodTable`, `appendixB_linear_zeroInit`, `appendixB_cyclic_zeroInit`, `appendixB_linear_nullInit`, `appendixB_cyclic_nullInit` |

## Formalization Notes

During formalization of Section 4.2 (`arXiv:2209.02147v1`, `main.tex:771-832`) and Appendix B (`main.tex:979-1072`), five subtle boundary details in the literal presentation of the inference algorithm and its proof sketch were identified, each confirmed by a `sorry`-free compiling counterexample under standard Lean axioms and resolved cleanly by a minimal repair under which Theorem 3 holds unconditionally:

1. **Method-call variable-assignment scoping (`main.tex:795, 811, 822-825`)**: In the literal expression analysis `analyzeExprRaw` (`main.tex:795`), the rule `⟦x^C.m(ȳ)⟧ := T(C, m) [this ↦ x, args(C, m) ↦ ȳ]` keeps the callee-binding substitution `[this ↦ x, args(C, m) ↦ ȳ]` inside the returned transformation component. When a method call appears inside a `let`-binding, that retained assignment overwrites the caller's `this` (and any identically named formal parameters) in subsequent expressions. On the well-formed, class-well-typed, shadowing-free, cast-free, field-free, null-free, recursion-free FJ program `callLeakProg` (`Node.id() { this }; Node.f(a) { let u = a^Node.id() in this }`), the literal iteration stabilizes at step 2 (`Papers.arxiv_2209_02147.callLeak_iterRaw_stabilizes`) and yields `M(Node, CreatedAt p₁, f, [CreatedAt p₂]) = {CreatedAt p₂}` (`Papers.arxiv_2209_02147.callLeak_literal_M_eq`), refuting both Figure 2 well-typedness (`Papers.arxiv_2209_02147.literal_inference_not_wellTyped_methodCall`) and operational soundness (`Papers.arxiv_2209_02147.literal_inference_not_sound_methodCall`).
2. **Nested `let`-binding variable-assignment scoping (`main.tex:789, 822-825`)**: Similarly, in `analyzeExprRaw`, the literal rule `⟦let x = e₁ in e₂⟧ := ⟦e₂⟧ ([x ↦ t] θ)` retains the local variable assignment `x ↦ t` after leaving the scope of `let x = e₁ in e₂`. Under nested shadowing (`letLeakProg`: `let y = new^{p₁} Node in let x = (let y = new^{p₂} Node in y) in y`), the inner `y ↦ CreatedAt p₂` overwrites the outer `y`, yielding `M(Node, r, shadow, []) = {CreatedAt p₂}` (`Papers.arxiv_2209_02147.letLeak_literal_M_eq`), which fails both Figure 2 well-typedness (`Papers.arxiv_2209_02147.literal_inference_not_wellTyped_letShadow`) and operational soundness (`Papers.arxiv_2209_02147.literal_inference_not_sound_letShadow`).
   - *Repair*: Applying `AbstractTransform.dropVars` (resetting variable assignments to identity while preserving all field constraints and already-substituted terms) at the boundaries of `letIn` and `call` in `analyzeExpr` eliminates both forms of variable leakage while preserving all interprocedural field constraints and return-type terms (`analyzeExpr_assign`, `analyzeExpr_sound`, `typeInference_wellTyped`, `typeInference_sound`). Notice that in Appendix B (`main.tex:1026-1052`), `Node.last` has no field updates and returns the same term `{this, this.next, this.next̄}` (`Papers.arxiv_2209_02147.appendixB_last_methodTable`).
3. **Initial field typing for freshly allocated objects (`main.tex:321, 810, 822-825, 1065`)**: In Section 2.1 (`main.tex:321`), `new^ℓ C` initializes all fields of a freshly allocated object to `null`. Initializing Step (a) of Phase 2 (`main.tex:810`) with the empty field typing `F₀ = ⊥` (`inferClassTableZero`) satisfies Figure 2 well-typedness (`Papers.arxiv_2209_02147.typeInference_wellTyped_zeroInit`), because Figure 2 `[new]` has no field-initialization premise, but breaks operational soundness (Theorem 3, Part 2) on any program that reads an uninitialized field (`uninitProg`: `let b = new^{p₁} Box in b^Box.val`), as proved in `Papers.arxiv_2209_02147.literal_inference_not_sound_uninitField` (the literal inferred return type is `∅`, whereas runtime evaluation returns `null`). Initializing Phase 2 with `nullInitFieldEnv` (`F₀(r, f) = {Null}` — matching the explicit `r₁.next : Null` entry written in Appendix B at `main.tex:1065`) yields `ClassTable.NullClosed`, ensuring both Figure 2 well-typedness (`Papers.arxiv_2209_02147.typeInference_wellTyped`) and operational soundness (`Papers.arxiv_2209_02147.typeInference_sound`). For Appendix B (`main.tex:1057-1071`), we verify both variants explicitly: under `F₀ = ⊥`, `Test.linear()` returns `{CreatedAt ℓ₁, CreatedAt ℓ₂}` (`Papers.arxiv_2209_02147.appendixB_linear_zeroInit`) and `Test.cyclic()` returns `{CreatedAt ℓ₃}` (`Papers.arxiv_2209_02147.appendixB_cyclic_zeroInit`); under `F₀ = {Null}`, reachability of `(r₁, next)` via `next̄` adds `Null` to both return types (`Papers.arxiv_2209_02147.appendixB_linear_nullInit`, `Papers.arxiv_2209_02147.appendixB_cyclic_nullInit`).
4. **Domain of `Fld(r)` under Figure 2 downcasts (`main.tex:559, 736-738, 761-764`)**: Because Figure 2's `[cast]` rule (`main.tex:736-738`) preserves the region set `R` without filtering out regions whose allocation class is not a subclass of the cast target `D`, an unreachable downcast `(Sub) o` on an object allocated as `Object` can place `CreatedAt p₁` into the receiver region set of a `[set]` rule for a field `f` not belonging to `Object`. If `Fld(CreatedAt p₁)` is restricted to `fields(Object)`, then `F(Sub, CreatedAt p₁, f) = ∅`, causing Figure 2 `[set]` to fail for any method table `T` and any initial field typing `initF` (`Papers.arxiv_2209_02147.classFiltered_inference_not_wellTyped_downcast` on the well-formed, class-well-typed program `castProg`). Using the universal field set `allFlds r = Set.univ` in the region-only abstraction resolves this unconditionally (`Papers.arxiv_2209_02147.typeInference_wellTyped_withInit`).
5. **Direction of the proof-sketch invariant (`main.tex:829`)**: The proof sketch at `main.tex:829` writes `Γ ⊢ e : R → R ⊆ Type(⟦e⟧(Γ))`, which does not hold literally because Figure 2 includes subsumption `[sub]` (`main.tex:731-734`), allowing arbitrary supersets `R` (confirmed by `Papers.arxiv_2209_02147.proofSketch_reverseInclusion_false` on `e = null`, `R = {Null, CreatedAt p₁}`). The sound direction needed to prove Figure 2 well-typedness of `inferClassTable` is that `analyzeExpr` directly constructs a valid Figure 2 typing derivation `Γ ⊢ e : Type(⟦e⟧(Γ))`, proved in `Papers.arxiv_2209_02147.analyzeExpr_sound`.
