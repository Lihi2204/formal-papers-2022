# Generating Tokenizers with Flat Automata (`arXiv:2209.10313`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Generating Tokenizers with Flat Automata* by Hans de Nivelle and Dina Muktubayeva (GandALF 2022, EPTCS 370), covering border functions, flat acceptors and regular operations, flat classifiers, subset-construction determinization, Hopcroft state minimization, optimal reachability functions, and all four running ASCII examples from the paper.

## Source & Attribution

- **Title**: *Generating Tokenizers with Flat Automata*
- **Author(s)**: Hans de Nivelle, Dina Muktubayeva
- **Copyright**: Copyright © 2022 Hans de Nivelle, Dina Muktubayeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10313 (`arXiv:2209.10313v1`); DOI: https://doi.org/10.4204/EPTCS.370.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- `Mathlib.Computability.Language`: Formal languages (`Language α`), language concatenation (`*`), union (`+`), empty-word language (`1`), and Kleene star (`KStar.kstar`).
- `Cslib.Computability.Automata.Acceptors.Acceptor`: `Acceptor α` instantiates `Cslib.Automata.Acceptor (Acceptor α) α` (`Acceptor.instCslibAcceptor`), defining `Acceptor.language` directly via `Cslib.Automata.Acceptor.language`.

## Module Structure

All declarations live under `namespace Papers.arxiv_2209_10313` and are exported via `Papers/arxiv_2209_10313.lean`:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `BorderFunc.lean` | §2, §4 (`Def_acc_simple`) | Well-ordered alphabets (`botChar`, `nextChar`), `BorderFunc`, `eval`, `IsMinimal`, `minimize`, `prod`, `map`, Boolean border-function constructors |
| `Acceptor.lean` | §3, §4 | `Acceptor`, `Step`/`Steps`/`Accepts`, `Cslib.Automata.Acceptor` bridge, `eps`, `ofBorderFunc`, `empty`, `concat`, `union`, `kleeneStar`, `kleenePlus`, `optional`, language theorems |
| `Classifier.lean` | §5 | `Classifier`, `Step`/`Steps`/`Reaches`, `WellFormed`, `Classifies`/`classify`, `stepDet`/`runDet`, `ofAcceptor`, `constError`, `addAcceptor` |
| `Determinization.lean` | §6 | `epsClosure`, `borders`, `setClass`, `determinize`, `classify_determinize`, `determinize_correct`, sharpness witness `not_classify_determinize_of_not_wellFormed` |
| `Hopcroft.lean` | §7 | `backTrans`, `StateEquiv`, `StatePartition`, `ofFun`, `hopcroftPartition`, `hopcroftPartition_sameBlock_iff` |
| `Minimization.lean` | §7 | `StatePartition.sortByMin`, `quotient`, `classify_quotient`, `minimize`, `classify_minimize`, `minimize_reduced`, `minimize_size_le_of_congruence`, `minimize_size_le_of_reachable` |
| `Reachability.lean` | §7 | `ReachabilityFunc`, `HasTokenPath`, `IsOptimalReachability`, `computeReachability`, `computeReachability_isOptimal`, `minimizeWithReachability` |
| `Examples.lean` | §3, §5, §6 | 7-bit `Ascii := Fin 128`, `Ex_ident`, `Ex_while`, `Ex_classifier` (literal & repaired `constErrorSink`), formalization-note witnesses |
| `ReachabilityExample.lean` | §7 | `Ex_reachability_while_for`, exact `computeReachability_forClassifier`, 5-state minimality |

## Paper-to-Lean Mapping

State arrays use 0-based indexing (`0 .. ‖A‖ - 1`, accepting state `‖A‖` for acceptors; error/initial state `0` for classifiers), which preserves all relative integer transition offsets identically to the paper's 1-based indexing (`1 .. ‖A‖`, accepting `‖A‖ + 1`, error/initial `1`).

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_10313.*`) |
| :--- | :--- |
| Def. `Def_alphabet` (L193) | `[LinearOrder α] [WellFoundedLT α] [Nonempty α]`, `botChar`, `nextChar` |
| Def. `Def_borderfunc` (L234) & Def. 2.3 (L249) | `BorderFunc`, `BorderFunc.botBorder`, `BorderFunc.eval` |
| Def. `Def_bord_minimal` (L259) | `BorderFunc.Equiv`, `BorderFunc.IsMinimal`, `BorderFunc.minimize`, `BorderFunc.minimize_le_of_equiv`, `BorderFunc.eq_minimize_of_isMinimal_of_equiv` |
| Def. `Def_border_product` (L295) | `BorderFunc.prod`, `BorderFunc.eval_prod` |
| Def. `Def_border_appl` (L310) | `BorderFunc.map`, `BorderFunc.eval_map`, `BorderFunc.isMinimal_map` |
| Def. `Def_acceptor` (L355) | `AcceptorState`, `Acceptor` |
| Def. `Def_run` (L430) | `Acceptor.Step`, `Acceptor.Steps`, `Acceptor.Accepts`, `Acceptor.language` |
| Ex. `Ex_ident` (L464) | `identAcceptor`, `mem_language_identAcceptor` |
| Ex. `Ex_while` (L490) | `whileAcceptor`, `mem_language_whileAcceptor` |
| Def. `Def_acc_simple` (L546) | `BorderFunc.{emptyBool,univBool,geBool,leBool,interBool,complBool,unionBool,sdiffBool}`, `Acceptor.empty` |
| Def. `Def_acc_from_borderfunc` (L584) | `Acceptor.eps`, `Acceptor.ofBorderFunc`, `Acceptor.language_eps`, `Acceptor.mem_language_ofBorderFunc` |
| Def. `Def_operations` (L615) & Thm. `Theorem_concatenation` (L627) | `Acceptor.concat`, `Acceptor.language_concat`, `Acceptor.mem_language_concat` |
| Def. `Def_union` (L671) & Thm. `Theorem_union` (L699) | `Acceptor.union`, `Acceptor.language_union`, `Acceptor.mem_language_union` |
| Def. `Def_kleene_star` (L734) & Thm. `Theorem_kleene_star` (L743) | `Acceptor.kleeneStar`, `Acceptor.language_kleeneStar`, `Acceptor.mem_language_kleeneStar` |
| Def. `Def_two_more` (L803) & Thm. `Theorem_two_more` (L817) | `Acceptor.kleenePlus`, `Acceptor.optional`, `Acceptor.language_kleenePlus`, `Acceptor.language_optional` |
| Def. `Def_classifier` (L847) | `ClassifierState`, `Classifier`, `Classifier.IsDeterministic` |
| Def. 5.2 (L883) | `Classifier.ofAcceptor`, `Classifier.constError`, `Classifier.addAcceptor`, `Classifier.wellFormed_addAcceptor` |
| Ex. `Ex_classifier` (L922) | `identWhileClassifier`, `classify_identWhile_while`, `classify_identWhile_while1`, `classify_identWhile_digit`, `constErrorSink`, `identWhileClassifierRepaired` |
| Def. 5.4 (L988) & Def. `Def_run_classifier` (L999) | `Classifier.Step`, `Classifier.Steps`, `Classifier.Reaches`, `Classifier.WellFormed`, `Classifier.Classifies`, `Classifier.classify` |
| Def. `Def_eps_clos` (L1047), `Def_border` (L1060), `Def_set_class` (L1086) | `Classifier.epsClosure`, `Classifier.borders`, `Classifier.setClass` |
| Def. `Def_determinization` (L1108) & Thm. `Theorem_determinization` (L1160) | `Classifier.determinize`, `Classifier.isDeterministic_determinize`, `Classifier.classify_determinize`, `Classifier.determinize_correct` |
| Def. `Def_min_data` (L1271) | `Classifier.StatePartition`, `Classifier.StatePartition.indexOf`, `Classifier.StatePartition.ofFun` |
| Def. `Def_hopcroft_algorithm` (L1304) & `Def_refine_sim` (L1347) | `Classifier.backTrans`, `Classifier.hopcroftPartition`, `Classifier.hopcroftPartition_sameBlock_iff` |
| Quotient & Minimization (§7, L1365–1378) | `Classifier.StatePartition.sortByMin`, `Classifier.quotient`, `Classifier.classify_quotient`, `Classifier.minimize`, `Classifier.classify_minimize`, `Classifier.minimize_reduced`, `Classifier.minimize_size_le_of_congruence`, `Classifier.minimize_size_le_of_reachable` |
| Def. 7.3 (L1400) & Def. `Def_comp_reachability` (L1421) | `Classifier.ReachabilityFunc`, `Classifier.IsOptimalReachability`, `Classifier.computeReachability`, `Classifier.computeReachability_isOptimal`, `Classifier.minimizeWithReachability` |
| Ex. `Ex_reachability_while_for` (L1457) | `forClassifier`, `computeReachability_forClassifier`, `size_minimize_forClassifier`, `size_minimizeWithReachability_forClassifier`, `forClassifier_initial_reachability_blocks` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2209.10313`), six minor slips in the compiled TeX were identified and resolved while preserving full mathematical fidelity:

1. **Acceptor configuration range in `Def_run` (`main.tex:433–434`, `arXiv:2209.10313`)**: The paper introduces configurations `(z, w)` with `1 ≤ z ≤ ‖A‖`, whereas acceptance (`main.tex:458`) writes `(1, ε) ⊢* (‖A‖ + 1, w)`. The intended configuration range is `1 ≤ z ≤ ‖A‖ + 1` (0-based: `0 ≤ z ≤ ‖A‖`), which is used in `Acceptor.Step` and `Acceptor.Steps.le_size`.
2. **Optional operator `A?` on the 0-state acceptor `A_ε` in `Def_two_more` (`main.tex:812–814`, `arXiv:2209.10313`)**: The paper defines `A? = A { 1 →^ε ‖A‖ + 1 }`. When `‖A‖ = 0` (`A = A_ε`), state `1` does not exist and `A_ε` already accepts `ε`. Accordingly, `Acceptor.optional` leaves `‖A‖ = 0` unchanged, preserving `Acceptor.language_optional` unconditionally; witnessed by `Papers.arxiv_2209_10313.optional_eps_language`.
3. **Self-loop `{ (σ_⊥, 0) }` in `C_e` and `Ex_classifier` (Definition 5.2 `main.tex:896`, `Ex_classifier` `main.tex:932`, `main.tex:966–967`, `arXiv:2209.10313`)**: Definition 5.2 defines `C_e = (∅, { (σ_⊥, 0) }, e)`, whose self-loop on state `1` allows a run of `C_e[t : A]` to consume an arbitrary prefix in state `1` before taking the `ε`-transition into `A`, thereby matching `Σ* · L(A)` rather than `L(A)`. We keep the literal `Classifier.constError` matching `main.tex:896`, prove the counterexample `Papers.arxiv_2209_10313.classify_identWhile_zero_a_literal` (showing `"0a"` is classified as `("0a", I)` by literal `Ex_classifier`), and provide the sink-state repair `Papers.arxiv_2209_10313.constErrorSink` with `{ (c_⊥, #) }` (matching `Ex_reachability_while_for` `main.tex:1464`) together with `Papers.arxiv_2209_10313.classify_identWhileRepaired_zero_a` (classifying `"0a"` as `("", E)`).
4. **Well-formedness typo `t_i ≠ t_i` in Definition 5.4 (`main.tex:988–993`, `arXiv:2209.10313`)**: Definition 5.4 prints `t_i ≠ t_i` instead of `t_i ≠ t_1` (as confirmed by the prose at `main.tex:980–982`, `994–995`, and `1174–1176`). Under the literal `t_i ≠ t_i` condition, every classifier would be vacuously well-formed and `Theorem_determinization` would fail. We formalize the intended condition `t_i = t_1` (`Classifier.WellFormed`) and witness sharpness via `Papers.arxiv_2209_10313.Classifier.not_classify_determinize_of_not_wellFormed`.
5. **Absolute vs. relative target offset in `Def_determinization` step 5 (`main.tex:1151`, `arXiv:2209.10313`)**: Step 5 writes `φ_i(σ) = H(S'')` rather than the relative offset `φ_i(σ) = H(S'') - i`, whereas `Def_classifier` (`main.tex:864–865`) and `Ex_reachability_while_for` (`main.tex:1464–1470`) use relative offsets satisfying `1 ≤ i + j ≤ ‖C‖`. `Classifier.determinize` stores relative offsets `H(S'') - i`; `Papers.arxiv_2209_10313.absolute_offset_out_of_bounds_witness` witnesses that absolute indices exceed the classifier state bound.
6. **Printed `(I, 1)` entries in `Ex_reachability_while_for` (`main.tex:1481–1482`, `arXiv:2209.10313`)**: The example prints `(I, 1)` in `ρ(3)` and `ρ(6)`. Because states `3` and `6` already carry token `I ≠ E`, `Def_comp_reachability` (`main.tex:1424`) assigns `(I, 0)` to both states. The induced 5-block partition `({1}, {2, 4, 5}, {3}, {6}, {7})` and 5-state minimality claim (`main.tex:1486–1487`) are unaffected; both the exact optimal reachability table and 5-state minimality are proved in `Papers.arxiv_2209_10313.computeReachability_forClassifier` and `Papers.arxiv_2209_10313.forClassifier_initial_reachability_blocks`.
